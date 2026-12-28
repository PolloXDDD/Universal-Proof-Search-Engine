import UniversalProofSearch.Kernel

/-!
# Common data for exact deduction

The search works in Lean's open telescope. No local declaration escapes:
solutions are abstracted over the telescope before kernel checking.
-/

namespace UniversalProofSearch
open Lean Meta

structure Metrics where
  facts : Nat := 0
  applications : Nat := 0
  merged : Nat := 0
  rules : Nat := 0
  shared : Nat := 0
  nodes : Nat := 0
  cacheHits : Nat := 0
  deriving Repr, Inhabited, ToJson

structure Derivation where
  proof : Expr
  method : String
  metrics : Metrics := {}
  deriving Inhabited

def localTerms : MetaM (Array Expr) := do
  let mut xs := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do xs := xs.push d.toExpr
  return xs

namespace Sharing

/-- Count incoming edges in a proof DAG. Descend only at the first visit.
A repeated parent should not multiply the counts of its descendants. -/
private structure Graph where
  seen : Std.HashSet Expr := {}
  many : Std.HashSet Expr := {}
  order : Array Expr := #[]

private partial def visit (e : Expr) : StateM Graph Unit := do
  if !e.isApp && !e.isLambda then return
  if (← get).seen.contains e then
    modify fun s => { s with many := s.many.insert e }
    return
  modify fun s => { s with seen := s.seen.insert e }
  if e.isLambda then
    visit e.bindingBody!
    return
  -- Partial application spines encode implicit arguments and are not lemmas.
  for arg in e.getAppArgs do visit arg
  modify fun s => { s with order := s.order.push e }

/-- Introduce a local lemma for a proof used by multiple parents. Extracted
lemmas are emitted in dependency order and never become global declarations. -/
def compress (root : Expr) : MetaM (Expr × Nat) := do
  let g := ((visit root).run {}).2
  if g.many.isEmpty then return (root, 0)
  let mut refs : Std.HashMap Expr Expr := {}
  let mut lets : Array (Expr × Expr × Expr) := #[]
  for e in g.order do
    if !g.many.contains e || e.hasLooseBVars then continue
    if ← isProof e then
      let type ← inferType e
      if type.isForall then continue
      let value := e.replace (fun x => refs[x]?)
      let alias := mkFVar (← mkFreshFVarId)
      lets := lets.push (alias, type, value)
      refs := refs.insert e alias
  let mut proof := root.replace (fun x => refs[x]?)
  for i in [:lets.size] do
    let j := lets.size - 1 - i
    let (ref, type, value) := lets[j]!
    proof := mkLet (.mkSimple s!"step{j+1}") type value (proof.abstract #[ref])
  return (proof, lets.size)

end Sharing

/-- The only choice for a definitional equality certificate is reflexivity. -/
def reflexivity (target : Expr) : MetaM (Option Expr) := do
  if let some (_, x, y) := target.eq? then
    if ← isDefEqGuarded x y then return some (← mkEqRefl x)
  if let some (a, b) := target.iff? then
    if ← isDefEqGuarded a b then return some (mkApp (mkConst ``Iff.rfl) a)
  if target.isConstOf ``True then return some (mkConst ``True.intro)
  return none

/-- Close a telescope and preserve the metrics for the open proof. -/
def underBinders (target : Expr) (act : Expr → MetaM (Option Derivation)) :
    MetaM (Option Derivation) :=
  forallTelescope target fun xs body => do
    let some d ← act body | return none
    let (proof, count) ← Sharing.compress d.proof
    let proof ← mkLambdaFVars xs proof
    return some { d with proof, metrics.shared := d.metrics.shared + count }

end UniversalProofSearch
