import UniversalProofSearch.Deduction

/-!
# Proof-producing reduced ordered decision diagrams

A node is interned by (variable, high child, low child). The order is first
occurrence in the proposition. No order optimization or statistical selection
is performed. An apply-cache entry stores both the result node and an equality
proof from the original binary operation to that node. The Lean kernel checks
all these equalities after reconstruction.
-/

namespace UniversalProofSearch.DecisionDiagram
open Lean Meta

private inductive Op where
  | conj | disj | imp | iff
  deriving BEq, Hashable, Inhabited

private def prop := mkSort .zero
private def top := mkConst ``True
private def bot := mkConst ``False
private def one := Level.succ .zero

private def arrow (x y : Expr) := Expr.forallE `_ x y .default

private def Op.expr : Op → Expr → Expr → Expr
  | .conj => mkAnd
  | .disj => mkOr
  | .imp => arrow
  | .iff => mkIff

private def Op.symbol : Op → Expr
  | .conj => mkConst ``And
  | .disj => mkConst ``Or
  | .iff => mkConst ``Iff
  | .imp => mkLambda `p .default prop (mkLambda `q .default prop
      (.forallE `_ (.bvar 1) (.bvar 1) .default))

private def eqP (a b : Expr) := mkApp3 (mkConst ``Eq [one]) prop a b
private def same (a : Expr) := mkApp2 (mkConst ``Eq.refl [one]) prop a

/-- A conversion holds its endpoints so composition never has to infer types. -/
private structure Conv where
  src : Expr
  dst : Expr
  proof : Expr
  deriving Inhabited

private def Conv.id (a : Expr) : Conv := ⟨a, a, same a⟩

private def Conv.sym (a : Conv) : Conv :=
  if a.src == a.dst then a else
    ⟨a.dst, a.src, mkApp4 (mkConst ``Eq.symm [one]) prop a.src a.dst a.proof⟩

private def Conv.trans (a b : Conv) : Conv :=
  if a.src == a.dst then b else if b.src == b.dst then a else
    ⟨a.src, b.dst, mkEqTransCoreProp a.src a.dst b.dst a.proof b.proof⟩

private def congruence (op : Op) (a b : Conv) : Conv := Id.run do
  let src := op.expr a.src b.src
  let dst := op.expr a.dst b.dst
  if src == dst then return .id src
  if op == .imp then
    return ⟨src, dst, mkApp6 (mkConst ``implies_congr [.zero, .zero])
      a.src a.dst b.src b.dst a.proof b.proof⟩
  let f := op.symbol
  let left := mkApp6 (mkConst ``congrArg [one, one]) prop (arrow prop prop)
    a.src a.dst f a.proof
  let proof := mkApp8 (mkConst ``congr [one, one]) prop prop (mkApp f a.src)
    (mkApp f a.dst) b.src b.dst left b.proof
  return ⟨src, dst, proof⟩

private structure Node where
  value : Expr
  variableId : Nat := 0
  high : Nat := 0
  low : Nat := 0
  deriving Inhabited

private structure Result where
  id : Nat
  conv : Conv
  deriving Inhabited

private structure Manager where
  nodes : Array Node := #[{ value := bot }, { value := top }]
  atoms : Array Expr := #[]
  unique : Std.HashMap (Nat × Nat × Nat) Nat := {}
  calls : Std.HashMap (Op × Nat × Nat) Result := {}
  formulas : Std.HashMap Expr Result := {}
  hits : Nat := 0
  reductions : Nat := 0
  deriving Inhabited

private abbrev M := StateRefT Manager MetaM

private def getNode (i : Nat) : M Node := return (← get).nodes[i]!

private def intern (v h l : Nat) : M Nat := do
  if h == l then
    modify fun s => { s with reductions := s.reductions + 1 }
    return h
  if let some i := (← get).unique[(v,h,l)]? then
    modify fun s => { s with hits := s.hits + 1 }
    return i
  let atom := (← get).atoms[v]!
  let hi := (← getNode h).value
  let lo := (← getNode l).value
  let dec := mkApp (mkConst ``Classical.propDecidable) atom
  let val := if h == 1 && l == 0 then atom else
    mkApp5 (mkConst ``ite [one]) prop atom dec hi lo
  let i := (← get).nodes.size
  modify fun s => { s with
    nodes := s.nodes.push ⟨val, v, h, l⟩
    unique := s.unique.insert (v,h,l) i }
  return i

private def cofactor (n : Node) (id v : Nat) (positive : Bool) : Nat :=
  if id < 2 || n.variableId != v then id else if positive then n.high else n.low

/-- Restrict a node under a local proof of the splitting literal. The
hypothesis is bound by exactly one lambda in `splitApply` below. -/
private def restrict (id v : Nat) (positive : Bool) : M Conv := do
  let n ← getNode id
  let dstId := cofactor n id v positive
  if dstId == id then return .id n.value
  let atom := (← get).atoms[v]!
  let dst := (← getNode dstId).value
  if n.high == 1 && n.low == 0 then
    let lemmaName := if positive then ``eq_true else ``eq_false
    return ⟨n.value, dst, mkApp2 (mkConst lemmaName) atom (.bvar 0)⟩
  let hi := (← getNode n.high).value
  let lo := (← getNode n.low).value
  let dec := mkApp (mkConst ``Classical.propDecidable) atom
  let lemmaName := if positive then ``ite_eq_left else ``ite_eq_right
  return ⟨n.value, dst, mkApp6 (mkConst lemmaName [one]) atom dec (.bvar 0) prop hi lo⟩

private def splitApply (op : Op) (x y v : Nat) (high low : Result) : M Result := do
  let id ← intern v high.id low.id
  let atom := (← get).atoms[v]!
  let src := op.expr (← getNode x).value (← getNode y).value
  let dst := (← getNode id).value
  let branch := fun (sign : Bool) (sub : Result) => do
    let a ← restrict x v sign
    let b ← restrict y v sign
    let c ← restrict id v sign
    let path := ((congruence op a b).trans sub.conv).trans c.sym
    let domain := if sign then atom else mkNot atom
    return mkLambda `branch .default domain path.proof
  let proof := mkApp4 (mkConst ``Classical.byCases) atom (eqP src dst)
    (← branch true high) (← branch false low)
  return ⟨id, src, dst, proof⟩

/-- Every terminal identity used by Apply has a matching theorem in Init. -/
private def terminal (op : Op) (x y : Nat) : M (Option Result) := do
  let a := (← getNode x).value
  let b := (← getNode y).value
  let src := op.expr a b
  let step := fun (id : Nat) (h : Expr) => do
    let dst := (← getNode id).value
    return some (Result.mk id ⟨src, dst, h⟩)
  let use := fun (id : Nat) (lemmaName : Name) (p : Expr) => step id (mkApp (mkConst lemmaName) p)
  match op with
  | .conj =>
    if x == 0 then return ← use 0 ``false_and b
    if x == 1 then return ← use y ``true_and b
    if y == 0 then return ← use 0 ``and_false a
    if y == 1 then return ← use x ``and_true a
    if x == y then return ← use x ``and_self a
  | .disj =>
    if x == 0 then return ← use y ``false_or b
    if x == 1 then return ← use 1 ``true_or b
    if y == 0 then return ← use x ``or_false a
    if y == 1 then return ← use 1 ``or_true a
    if x == y then return ← use x ``or_self a
  | .imp =>
    if x == 0 then return ← use 1 ``false_implies b
    if x == 1 then return ← use y ``true_implies b
    if y == 1 then return ← step 1 (mkApp (mkConst ``implies_true [.zero]) a)
    if x == y then
      return ← step 1 (mkApp3 (mkConst ``propext) src top (mkApp (mkConst ``imp_self) a))
  | .iff =>
    if x == 1 then return ← use y ``true_iff b
    if y == 1 then return ← use x ``iff_true a
    if x == y then return ← use 1 ``iff_self a
  return none

private partial def combine (op : Op) (x y : Nat) : M Result := do
  if let some r := (← get).calls[(op,x,y)]? then
    modify fun s => { s with hits := s.hits + 1 }
    return r
  checkSystem "decision diagram"
  let result ← do
    if let some r ← terminal op x y then pure r
    else
      let a ← getNode x
      let b ← getNode y
      let v := if x < 2 then b.variableId else if y < 2 then a.variableId else
        min a.variableId b.variableId
      let hi ← combine op (cofactor a x v true) (cofactor b y v true)
      let lo ← combine op (cofactor a x v false) (cofactor b y v false)
      splitApply op x y v hi lo
  modify fun s => { s with calls := s.calls.insert (op,x,y) result }
  return result

private partial def normalize (t : Expr) : M Result := do
  let t := t.consumeMData
  if let some r := (← get).formulas[t]? then
    modify fun s => { s with hits := s.hits + 1 }
    return r
  let binary := fun (op : Op) (a b : Expr) => do
    let x ← normalize a
    let y ← normalize b
    let r ← combine op x.id y.id
    return { r with conv := (congruence op x.conv y.conv).trans r.conv }
  let result ← do
    if t == top then pure (Result.mk 1 (.id top))
    else if t == bot then pure (Result.mk 0 (.id bot))
    else if let some (a,b) := t.and? then binary .conj a b
    else if t.isAppOfArity ``Or 2 then binary .disj t.appFn!.appArg! t.appArg!
    else if let some (a,b) := t.iff? then binary .iff a b
    else if let some a := t.not? then binary .imp a bot
    else if let some (a,b) := t.arrow? then
      if ← isProp a then binary .imp a b else atom t
    else if let some (α,a,b) := t.eq? then
      if α == prop then
        let r ← binary .iff a b
        let h := mkApp3 (mkConst ``propext) t (mkIff a b) (mkApp2 (mkConst ``eq_iff_iff) a b)
        let p : Conv := ⟨t, mkIff a b, h⟩
        pure { r with conv := p.trans r.conv }
      else atom t
    else atom t
  modify fun s => { s with formulas := s.formulas.insert t result }
  return result
where
  atom (t : Expr) : M Result := do
    let index := (← get).atoms.size
    modify fun s => { s with atoms := s.atoms.push t }
    return ⟨← intern index 1 0, .id t⟩

/-- Treat non-propositional structure as uninterpreted atoms. A non-true
root therefore gives no verdict on the original Lean proposition. -/
def prove (target : Expr) (premises : Array Expr := #[]) : MetaM (Option Derivation) := do
  let mut inputs := #[]
  let mut formula := target
  for h in (← localTerms) ++ premises do
    let t ← inferType h
    if ← isProp t then
      inputs := inputs.push h
      formula := arrow t formula
  let (result, state) ← (normalize formula).run {}
  if result.id != 1 then return none
  let root := mkApp4 (mkConst ``Eq.mpr [.zero]) formula top result.conv.proof (mkConst ``True.intro)
  return some {
    proof := mkAppN root inputs.reverse, method := "bdd"
    metrics := {
      nodes := state.nodes.size, applications := state.calls.size
      facts := state.atoms.size, cacheHits := state.hits, merged := state.reductions
    }
  }

end UniversalProofSearch.DecisionDiagram
