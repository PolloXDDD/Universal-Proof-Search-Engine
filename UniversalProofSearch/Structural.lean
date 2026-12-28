import UniversalProofSearch.Deduction

/-!
# Exact local rewriting, extensionality and induction

The structural pass enumerates induction variables in binder order. Every
minor premise must be solved in its own context. Equality rewrites form a
breadth-first graph over goals, with both orientations of each hypothesis.
The auxiliary height bound is separate from the universal schedule.
-/

namespace UniversalProofSearch.Structural
open Lean Meta

abbrev Discharge := Expr → MetaM (Option Derivation)

private def normalize (goal : Expr) : MetaM Expr := do
  let goal ← Core.betaReduce goal
  if let some (_,lhs,rhs) := goal.eq? then
    let a ← reduce lhs
    let b ← reduce rhs
    return ← mkEq a b
  return goal

private def rules (premises : Array Expr) : MetaM (Array Expr) := do
  let mut rs := #[]
  for h in (← localTerms) ++ premises do
    let type := (← inferType h).consumeMData
    let head := type.getForallBody
    if head.eq?.isNone && head.iff?.isNone then continue
    rs := rs.push h
    if type.eq?.isSome then
      let reduced ← normalize type
      if reduced != type then rs := rs.push (mkExpectedPropHint h reduced)
  return rs

private structure Path where
  goal : Expr
  conversion : Option Expr
  deriving Inhabited

/-- Definitional normalization costs no rewrite. Every other edge is a
proof of equality between the original and the transformed proposition. -/
def rewrite (target : Expr) (base : Discharge) (premises : Array Expr := #[])
    (height := 2) (checkRoot := true) : MetaM (Option Derivation) := do
  let first ← normalize target
  if first != target || checkRoot then
    if let some d ← base first then return some d
  if height == 0 then return none
  let eqs ← rules premises
  if eqs.isEmpty then return none
  let witness ← mkFreshExprMVar target
  let mut seen : Std.HashSet Expr := {first}
  let mut layer : Array Path := #[⟨first, none⟩]
  let mut applications := 0
  let mut duplicates := 0
  for depth in [:height] do
    let mut next := #[]
    for path in layer do
      for eq in eqs do
        for reversed in [false,true] do
          checkSystem "local rewriting"
          let some r ← observing? (witness.mvarId!.rewrite path.goal eq reversed
            { transparency := .default }) | continue
          if !r.mvarIds.isEmpty then continue
          let newGoal ← normalize (← instantiateMVars r.eNew)
          if newGoal.hasMVar then continue
          applications := applications + 1
          if seen.contains newGoal then
            duplicates := duplicates + 1
            continue
          seen := seen.insert newGoal
          let step ← instantiateMVars r.eqProof
          if step.hasMVar then continue
          let conversion ← mkEqTrans? path.conversion (some step)
          if let some d ← base newGoal then
            let some h := conversion | continue
            let proof ← mkEqMPR h d.proof
            return some {
              proof, method := "rewrite"
              metrics := { nodes := seen.size, rules := depth + 1,
                           applications, merged := duplicates }
            }
          next := next.push ⟨newGoal, conversion⟩
    if next.isEmpty then break
    layer := next
  return none

def extensionality (target : Expr) (base : Discharge) : MetaM (Option Derivation) := do
  let some (type, f, g) := target.eq? | return none
  let .forallE _ domain body bi ← whnfD type | return none
  withLocalDecl `x bi domain fun x => do
    let pointwise ← mkEq (mkApp f x) (mkApp g x)
    let some r ← base pointwise | return none
    let fn ← mkLambdaFVars #[x] r.proof
    let u ← getLevel domain
    let v ← getLevel (body.instantiate1 x)
    let motive := mkLambda `x bi domain body
    let proof := mkApp5 (mkConst ``funext [u,v]) domain motive f g fn
    return some { r with proof, method := "extensionality" }

private def attempt (target major : Expr) (recName : Name) (base : Discharge)
    (height : Nat) (premises : Array Expr) (generalize : Array FVarId) :
    MetaM (Option Derivation) := do
  let witness ← mkFreshExprMVar target
  let mut goal := witness.mvarId!
  if !generalize.isEmpty then
    let (_,g) ← goal.revert generalize
    goal := g
  let subgoals ← goal.induction major.fvarId! recName
  let mut edges := 0
  for subgoal in subgoals do
    let g := subgoal.mvarId
    let result ← g.withContext do
      let type ← Core.betaReduce (← g.getType)
      let live := premises.filter (fun p => !p.hasFVar)
      underBinders type fun t => rewrite t base live height
    let some d := result | return none
    edges := edges + d.metrics.rules
    g.assign d.proof
  let proof ← instantiateMVars witness
  if proof.hasMVar then return none
  return some {
    proof, method := "induction"
    metrics := { rules := edges + 1, nodes := subgoals.size, facts := generalize.size }
  }

/-- Try both the fixed-parameter and universally generalized motives. Traces
of failed recursors are restored, including all metavariable assignments. -/
def induction (target : Expr) (base : Discharge) (height := 2)
    (premises : Array Expr := #[]) : MetaM (Option Derivation) := do
  let xs ← localTerms
  for i in [:xs.size] do
    let arg := xs[i]!
    let type ← inferType arg
    let some n := type.getAppFn.constName? | continue
    let some (.inductInfo _) := (← getEnv).find? n | continue
    if (← isProp type) && n != ``Exists then continue
    let recName := mkRecName n
    let later := (xs.extract (i+1) xs.size).map Expr.fvarId!
    let schemes := if later.isEmpty then #[#[]] else #[#[],later]
    for generalize in schemes do
      let state ← saveState
      let result ← observing? (attempt target arg recName base height premises generalize)
      state.restore
      if let some (some d) := result then return some d
  return none

end UniversalProofSearch.Structural
