import UniversalProofSearch.Deduction
import Lean.Meta.Sym.Arith.ToExpr

/-!
# Canonical polynomial certificates

The reifier treats unsupported subterms as independent indeterminates. In
particular natural subtraction is never confused with ring subtraction.
The proof is an application of Lean's reflection theorems in Init. No
invocation of the general-purpose grind tactic or external solver is needed.
-/

namespace UniversalProofSearch.Polynomial
open Lean Meta

abbrev SyntaxTree := Grind.CommRing.Expr
abbrev Poly := Grind.CommRing.Poly
abbrev Mon := Grind.CommRing.Mon

inductive Domain where
  | nat | int
  deriving Inhabited, BEq, Repr

def Domain.type : Domain → Expr
  | .nat => mkConst ``Nat
  | .int => mkConst ``Int

def domain? (type : Expr) : Option Domain :=
  if type.isConstOf ``Nat then some .nat else
  if type.isConstOf ``Int then some .int else none

structure Symbols where
  vars : Array Expr := #[]
  ids : Std.HashMap Expr Nat := {}
  encoded : Std.HashMap Expr SyntaxTree := {}
  hits : Nat := 0
  deriving Inhabited

abbrev Reifier := StateRefT Symbols MetaM

private def atom (e : Expr) : Reifier SyntaxTree := do
  let s ← get
  if let some i := s.ids[e]? then return .var i
  let i := s.vars.size
  set {s with vars := s.vars.push e, ids := s.ids.insert e i}
  return .var i

private def binary (e : Expr) (proj direct : Name) : Bool :=
  e.isAppOfArity proj 6 || e.isAppOfArity direct 2

/-- A fixed syntactic interpretation. Identical opaque subterms get the same
variable, so cancellation also works around nested uninterpreted expressions. -/
partial def reify (d : Domain) (input : Expr) : Reifier SyntaxTree := do
  let e := input.consumeMData.headBeta
  if let some r := (← get).encoded[e]? then
    modify fun s => { s with hits := s.hits + 1 }
    return r
  let r ← encode e
  modify fun s => { s with encoded := s.encoded.insert e r }
  return r
where
  encode (e : Expr) : Reifier SyntaxTree := do
    if d == .nat then
      if let some n ← getNatValue? e then return .num n
      if e.isConstOf ``Nat.zero then return .num 0
      if e.isAppOfArity ``Nat.succ 1 then return .add (← reify d e.appArg!) (.num 1)
    else
      if let some z ← getIntValue? e then return .num z
      if e.isAppOfArity ``Int.ofNat 1 then
        if let some n ← getNatValue? e.appArg! then return .num n
      if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Int.neg 1 then
        return .neg (← reify d e.appArg!)
      if binary e ``HSub.hSub ``Int.sub then
        return .sub (← reify d e.appFn!.appArg!) (← reify d e.appArg!)
    if binary e ``HAdd.hAdd (if d == .nat then ``Nat.add else ``Int.add) then
      return .add (← reify d e.appFn!.appArg!) (← reify d e.appArg!)
    if binary e ``HMul.hMul (if d == .nat then ``Nat.mul else ``Int.mul) then
      return .mul (← reify d e.appFn!.appArg!) (← reify d e.appArg!)
    if e.isAppOfArity ``HPow.hPow 6 || e.isAppOfArity ``Nat.pow 2 || e.isAppOfArity ``Int.pow 2 then
      if let some n ← getNatValue? e.appArg! then
        return .pow (← reify d e.appFn!.appArg!) n
    atom e

/-- Bound the number of distributed products before materializing them.
An oversized expression is outside this finite procedure. -/
private def expansion (limit : Nat) : SyntaxTree → Nat
  | .var _ | .num _ | .natCast _ | .intCast _ => 1
  | .add a b | .sub a b => min (limit+1) (expansion limit a + expansion limit b)
  | .neg a => expansion limit a
  | .mul a b => min (limit+1) (expansion limit a * expansion limit b)
  | .pow a k =>
    if k > limit then limit + 1 else
    let width := expansion limit a
    if width ≤ 1 then 1 else if k > limit.log2 then limit + 1 else min (limit+1) (width ^ k)

def normalized? (e : SyntaxTree) (limit := 4096) : Option Poly :=
  if expansion limit e ≤ limit then some e.toPoly else none

def encodePair (d : Domain) (lhs rhs : Expr) : MetaM (SyntaxTree × SyntaxTree × Symbols) := do
  let (x, state) ← (reify d lhs).run {}
  let (y, state) ← (reify d rhs).run state
  return (x,y,state)

private def context (d : Domain) (s : Symbols) : MetaM Expr := do
  let vars := if s.vars.isEmpty then #[if d == .nat then mkNatLit 0 else toExpr (0 : Int)]
    else s.vars
  if h : 0 < vars.size then
    RArray.toExpr d.type id (RArray.ofArray vars h)
  else unreachable!

def certificate (d : Domain) (s : Symbols) (x y : SyntaxTree) : MetaM Expr := do
  let ctx ← context d s
  let lhs := Sym.Arith.ofRingExpr x
  let rhs := Sym.Arith.ofRingExpr y
  match d with
  | .nat =>
    let inst ← synthInstance (mkApp (mkConst ``Grind.CommSemiring [.zero]) d.type)
    return mkApp6 (mkConst ``Grind.CommRing.eq_normS [.zero]) d.type inst ctx lhs rhs
      (← mkEqRefl (mkConst ``Bool.true))
  | .int =>
    let inst ← synthInstance (mkApp (mkConst ``Grind.CommRing [.zero]) d.type)
    let theoremFn := mkApp4 (mkConst ``Grind.CommRing.Expr.denote_toPolyX_k [.zero])
      d.type inst ctx (mkConst ``Bool.false)
    mkEqTrans (← mkEqSymm (mkApp theoremFn lhs)) (mkApp theoremFn rhs)

def equal (d : Domain) (lhs rhs : Expr) : MetaM (Option Derivation) := do
  let (a,b,s) ← encodePair d lhs rhs
  let some x := normalized? a | return none
  let some y := normalized? b | return none
  unless x == y do return none
  let proof ← certificate d s a b
  -- Check the interpretation as well as the polynomial identity. This matters
  -- when a local notation or typeclass instance changes the operation.
  unless ← isDefEqGuarded (← inferType proof) (← mkEq lhs rhs) do return none
  return some {
    proof, method := "polynomial"
    metrics := { nodes := s.encoded.size, facts := s.vars.size, cacheHits := s.hits }
  }

def prove (target : Expr) : MetaM (Option Derivation) := do
  let some (α,lhs,rhs) := target.eq? | return none
  let some domain := domain? α | return none
  equal domain lhs rhs

/-- Reduction is accepted only when Lean can show that the decision procedure
returns true. The witness contains a kernel equality with reflexive proof. -/
def compute (target : Expr) : MetaM (Option Derivation) := do
  if target.hasFVar || target.hasMVar then return none
  let some decision ← observing? (mkDecide target) | return none
  unless ← isDefEqGuarded decision (mkConst ``Bool.true) do return none
  let result := mkApp3 (mkConst ``of_decide_eq_true) target decision.appArg!
    (← mkEqRefl (mkConst ``Bool.true))
  return some { proof := result, method := "decide" }

end UniversalProofSearch.Polynomial
