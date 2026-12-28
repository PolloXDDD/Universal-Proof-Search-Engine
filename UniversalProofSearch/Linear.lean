import UniversalProofSearch.Elimination
import UniversalProofSearch.Polynomial

/-!
# From a combination of rows to a Lean proof

Normalize both sides of each comparison in one symbol table, then regard
each monomial as a column. Fourier–Motzkin elimination produces a vector of
natural multipliers. Only the final nonzero entries are replayed. Soundness
depends on the inequalities and a polynomial equality checked by Lean, not
on the implementation of elimination.
-/

namespace UniversalProofSearch.Linear
open Lean Meta Polynomial

private structure Bound where
  lhs : Expr
  rhs : Expr
  proof : Expr
  deriving Inhabited

private inductive Relation where
  | le | lt | eq
  deriving BEq

private def relation? (t : Expr) : Option (Domain × Relation × Expr × Expr) := do
  let t := t.consumeMData
  if let some (α,a,b) := t.eq? then return (← domain? α,.eq,a,b)
  if t.getAppNumArgs == 4 then
    let d ← domain? t.getAppArgs[0]!
    let a := t.appFn!.appArg!
    let b := t.appArg!
    if t.isAppOf ``LE.le then return (d,.le,a,b)
    if t.isAppOf ``GE.ge then return (d,.le,b,a)
    if t.isAppOf ``LT.lt then return (d,.lt,a,b)
    if t.isAppOf ``GT.gt then return (d,.lt,b,a)
  if t.isAppOfArity ``Nat.le 2 then return (.nat,.le,t.appFn!.appArg!,t.appArg!)
  if t.isAppOfArity ``Nat.lt 2 then return (.nat,.lt,t.appFn!.appArg!,t.appArg!)
  none

private def num (d : Domain) (n : Nat) : Expr :=
  if d == .nat then mkNatLit n else mkIntLit n

private def law (d : Domain) (nat int : Name) : Expr :=
  mkConst (if d == .nat then nat else int)

private def ltIff (d : Domain) (a b : Expr) :=
  mkApp2 (law d ``Nat.lt_iff_add_one_le ``Int.lt_iff_add_one_le) a b

private def strict (d : Domain) (a b h : Expr) : MetaM Bound := do
  let lhs ← mkAdd a (num d 1)
  return ⟨lhs, b, ← mkAppM ``Iff.mp #[ltIff d a b, h]⟩

private def bounds (d : Domain) (premises : Array Expr) : MetaM (Array Bound) := do
  let mut result := #[]
  for h in premises do
    let t := (← inferType h).consumeMData
    if let some p := t.not? then
      let some (domain,rel,a,b) := relation? p | continue
      if d != domain then continue
      if rel == .lt then
        let le := if d == .nat then mkApp3 (mkConst ``Nat.le_of_not_lt) a b h
                  else mkApp3 (mkConst ``Int.le_of_not_gt) b a h
        result := result.push ⟨b,a,le⟩
      else if rel == .le then
        let lt := mkApp3 (law d ``Nat.lt_of_not_le ``Int.lt_of_not_ge) a b h
        result := result.push (← strict d b a lt)
    else
      let some (domain,rel,a,b) := relation? t | continue
      if d != domain then continue
      match rel with
      | .le => result := result.push ⟨a,b,h⟩
      | .lt => result := result.push (← strict d a b h)
      | .eq =>
        let le := law d ``Nat.le_of_eq ``Int.le_of_eq
        result := result.push ⟨a,b,mkApp3 le a b h⟩
        result := result.push ⟨b,a,mkApp3 le b a (← mkEqSymm h)⟩
  return result

private def factors (vars : Array Expr) (mon : Mon) (halve := false) :
    MetaM (Option Expr) := do
  let mut rest := mon
  let mut val : Option Expr := none
  while let .mult p tail := rest do
    if halve && p.k % 2 != 0 then return none
    let k := if halve then p.k / 2 else p.k
    let term := vars[p.x]!
    let pow ← if k == 1 then pure term else mkAppM ``HPow.hPow #[term,mkNatLit k]
    val ← match val with
      | none => pure (some pow)
      | some prev => some <$> mkMul prev pow
    rest := tail
  return val

private def nonnegative (d : Domain) (vars : Array Expr) (m : Mon) : MetaM (Option Bound) := do
  if d == .nat then
    let some v ← factors vars m | return none
    return some ⟨num d 0, v, mkApp (mkConst ``Nat.zero_le) v⟩
  let some root ← factors vars m true | return none
  let sq ← mkAppM ``HPow.hPow #[root,mkNatLit 2]
  return some ⟨num d 0, sq, mkApp (mkConst ``Int.sq_nonneg) root⟩

private def index (ps : Array Poly) : Array Mon × Std.HashMap Mon Nat := Id.run do
  let mut mons := #[]
  let mut ids : Std.HashMap Mon Nat := {}
  for p in ps do
    let mut r := p
    while let .add _ mon tail := r do
      unless ids.contains mon do
        ids := ids.insert mon mons.size
        mons := mons.push mon
      r := tail
  return (mons,ids)

private def row (p : Poly) (ids : Std.HashMap Mon Nat) (n i : Nat) : Elimination.Row := Id.run do
  let mut columns := Array.replicate ids.size (0 : Int)
  let mut rest := p
  while let .add k m tail := rest do
    columns := columns.set! ids[m]! k
    rest := tail
  let .num k := rest | unreachable!
  return ⟨k, columns, (Array.replicate n 0).set! i 1⟩

private def system (d : Domain) (inputs : Array Bound) :
    MetaM (Array Bound × Array Elimination.Row) := do
  let mut symbols : Symbols := {}
  let mut inequalities := #[]
  let mut polys := #[]
  for h in inputs do
    let (a, s) ← (reify d h.lhs).run symbols
    let (b, s) ← (reify d h.rhs).run s
    symbols := s
    let some p := normalized? (.sub b a) | continue
    inequalities := inequalities.push h
    polys := polys.push p
  let (mons,ids) := index polys
  for mon in mons do
    if let some bound ← nonnegative d symbols.vars mon then
      inequalities := inequalities.push bound
      polys := polys.push (.add 1 mon (.num 0))
  let rows := polys.mapIdx fun i p => row p ids polys.size i
  return (inequalities,rows)

private def scale (d : Domain) (e : Bound) (weight : Nat) : MetaM Bound := do
  if weight == 1 then return e
  let k := num d weight
  let lhs ← mkMul k e.lhs
  let rhs ← mkMul k e.rhs
  let h := if d == .nat then mkApp4 (mkConst ``Nat.mul_le_mul_left) e.lhs e.rhs k e.proof
    else mkApp5 (mkConst ``Int.mul_le_mul_of_nonneg_left) e.lhs e.rhs k e.proof
      (mkApp (mkConst ``Int.zero_le_ofNat) (mkNatLit weight))
  return ⟨lhs, rhs, h⟩

private def add (d : Domain) (a b : Bound) : MetaM Bound := do
  let h := mkApp6 (law d ``Nat.add_le_add ``Int.add_le_add) a.lhs a.rhs b.lhs b.rhs a.proof b.proof
  return ⟨← mkAdd a.lhs b.lhs, ← mkAdd a.rhs b.rhs, h⟩

private def contradict (d : Domain) (inputs : Array Bound) : MetaM (Option Derivation) := do
  let (ineqs,rows) ← system d inputs
  let (some bad,stats) := Elimination.refute rows | return none
  let mut total : Option Bound := none
  let mut used := 0
  for i in [:ineqs.size] do
    let w := bad.weights[i]!
    if w == 0 then continue
    used := used + 1
    let term ← scale d ineqs[i]! w
    total ← match total with
      | none => pure (some term)
      | some prev => some <$> add d prev term
  let some sum := total | return none
  let gap := num d bad.constant.natAbs
  let rhsPlus ← mkAdd sum.rhs gap
  let some eq ← Polynomial.equal d sum.lhs rhsPlus | return none
  let pos ← mkDecideProof (← mkLt (num d 0) gap)
  let lower := if d == .nat then mkApp3 (mkConst ``Nat.lt_add_of_pos_right) gap sum.rhs pos
    else mkApp3 (mkConst ``Int.lt_add_of_pos_right) sum.rhs gap pos
  let test ← withLocalDeclD `x d.type fun x => do
    mkLambdaFVars #[x] (← mkLt sum.rhs x)
  let lt ← mkEqMPR (← mkCongrArg test eq.proof) lower
  let conflict := mkApp4 (law d ``Nat.lt_of_lt_of_le ``Int.lt_of_lt_of_le)
    sum.rhs sum.lhs sum.rhs lt
  let proof := mkApp2 (law d ``Nat.lt_irrefl ``Int.lt_irrefl) sum.rhs (mkApp conflict sum.proof)
  return some {
    proof, method := "elimination"
    metrics := { facts := used, rules := stats.combinations, nodes := stats.peak
                 merged := stats.duplicates, applications := rows.size }
  }

private def le (d : Domain) (a b : Expr) (input : Array Bound) : MetaM (Option Derivation) := do
  withLocalDeclD `h (← mkLt b a) fun h => do
    let neg ← strict d b a h
    let some r ← contradict d (input.push neg) | return none
    let fn ← mkLambdaFVars #[h] r.proof
    let proof := if d == .nat then mkApp3 (mkConst ``Nat.le_of_not_lt) b a fn
      else mkApp3 (mkConst ``Int.le_of_not_gt) a b fn
    return some {r with proof}

def prove (target : Expr) (premises : Array Expr := #[]) : MetaM (Option Derivation) := do
  let all := (← localTerms) ++ premises
  if let some (d,rel,a,b) := relation? target then
    let input ← bounds d all
    match rel with
    | .le => return ← le d a b input
    | .lt =>
      let some ab ← le d (← mkAdd a (num d 1)) b input | return none
      return some {ab with proof := ← mkAppM ``Iff.mpr #[ltIff d a b, ab.proof]}
    | .eq =>
      let some ab ← le d a b input | return none
      let some ba ← le d b a input | return none
      let proof := mkApp4 (law d ``Nat.le_antisymm ``Int.le_antisymm) a b ab.proof ba.proof
      return some {ab with proof, metrics.rules := ab.metrics.rules + ba.metrics.rules}
  for d in [Domain.nat, .int] do
    let input ← bounds d all
    if input.isEmpty then continue
    if let some r ← contradict d input then
      return some { r with proof := ← mkFalseElim target r.proof }
  return none

end UniversalProofSearch.Linear
