import UniversalProofSearch.Deduction

/-!
# Typed saturation with proof irrelevance

An implication is compiled into a subscription keyed by its domain. Both
arrival orders (an argument before a function or after it) fire the same
application once. This is a semi-naive join on Lean types. Two proofs of the
same proposition share a slot. Two data terms of the same type do not.

A stratum closes all ordinary propositional implications before moving to the
next height of data or dependent applications. Logical introductions are
compiled once per encountered formula, including existential witnesses.
-/

namespace UniversalProofSearch.Closure
open Lean Meta

private structure Entry where
  value : Expr
  type : Expr
  deriving Inhabited

private structure Table where
  facts : Std.HashMap Expr Expr := {}
  data : Std.HashSet Expr := {}
  byType : Std.HashMap Expr (Array Expr) := {}
  waiting : Std.HashMap Expr (Array Entry) := {}
  compiled : Std.HashSet Expr := {}
  current : Array Entry := #[]
  next : Array Entry := #[]
  metrics : Metrics := {}
  deriving Inhabited

private abbrev M := StateRefT Table MetaM

/-- Use definitional identities only. No rewrites are selected by a score. -/
private def key (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta.consumeMData
  if let some p := e.not? then .forallE `_ p (mkConst ``False) .default
  else if let some (α, x, y) := e.ne? then
    let us := e.getAppFn.constLevels!
    .forallE `_ (mkApp3 (mkConst ``Eq us) α x y) (mkConst ``False) .default
  else e

private def queue (v ty : Expr) (later := false) : M Unit := do
  let item : Entry := ⟨v, key ty⟩
  if later then modify fun s => { s with next := s.next.push item }
  else modify fun s => { s with current := s.current.push item }

private def addTerm (v : Expr) : M Unit := do
  queue v (← inferType v)

private def rule (v : Expr) : M Unit := do
  addTerm v
  modify fun s => { s with metrics.rules := s.metrics.rules + 1 }

/-- A finite compiler over the connective subformulas of the current sequent. -/
private partial def compile (type : Expr) : M Unit := do
  let t := key type
  if (← get).compiled.contains t then return
  modify fun s => { s with compiled := s.compiled.insert t }
  if let some (a,b) := t.and? then
    rule (mkApp2 (mkConst ``And.intro) a b)
    compile a
    compile b
  else if t.isAppOfArity ``Or 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    rule (mkApp2 (mkConst ``Or.inl) a b)
    rule (mkApp2 (mkConst ``Or.inr) a b)
    compile a
    compile b
  else if let some (a,b) := t.iff? then
    rule (mkApp2 (mkConst ``Iff.intro) a b)
    compile a
    compile b
  else if t.isAppOfArity ``Exists 2 then
    let α := t.appFn!.appArg!
    let predicate := t.appArg!
    rule (mkApp2 (mkConst ``Exists.intro t.getAppFn.constLevels!) α predicate)
  else if let some (a, b) := t.arrow? then
    compile a
    compile b
  else if let some h ← reflexivity t then
    queue h t

private def projections (v t : Expr) : M Unit := do
  if let some (a,b) := t.and? then
    queue (mkApp3 (mkConst ``And.left) a b v) a
    queue (mkApp3 (mkConst ``And.right) a b v) b
  else if let some (a,b) := t.iff? then
    addTerm (mkApp3 (mkConst ``Iff.mp) a b v)
    addTerm (mkApp3 (mkConst ``Iff.mpr) a b v)
  else if let some (_,x,y) := t.eq? then
    unless x == y do addTerm (← mkEqSymm v)

private def fire (fn : Entry) (x : Expr) : M Unit := do
  let .forallE _ d b _ := fn.type | return
  let dep := b.hasLooseBVar 0
  let simple ← if dep then pure false else isProp d
  let result := if dep then b.instantiate1 x else b
  queue (mkApp fn.value x) result (!simple)
  modify fun s => { s with metrics.applications := s.metrics.applications + 1 }

private def duplicate : M Unit :=
  modify fun s => { s with metrics.merged := s.metrics.merged + 1 }

/-- Returns the proof at the first closed goal, after quotienting equivalent proofs. -/
private def insert (item : Entry) (goal : Expr) : M (Option Expr) := do
  let t := item.type
  let v := item.value
  let proof ← isProp t
  if proof then
    if (← get).facts.contains t then duplicate; return none
    if t == goal then return some v
    if t.isConstOf ``False then return some (← mkFalseElim goal v)
    modify fun s => { s with facts := s.facts.insert t v }
  else
    if (← get).data.contains v then duplicate; return none
    modify fun s => { s with data := s.data.insert v }
  modify fun s => { s with metrics.facts := s.metrics.facts + 1 }
  -- Existing functions consume this argument.
  for f in (← get).waiting.getD t #[] do fire f v
  modify fun s => { s with byType := s.byType.alter t (fun old => some ((old.getD #[]).push v)) }
  -- A new function consumes previous arguments, then subscribes to future ones.
  if let .forallE _ d _ _ := t then
    let domain := key d
    for x in (← get).byType.getD domain #[] do fire item x
    modify fun s =>
      { s with waiting := s.waiting.alter domain (fun old => some ((old.getD #[]).push item)) }
    if !d.hasLooseBVars && (← isProp d) then compile d
  if proof then projections v t
  return none

private def close (target : Expr) (seeds : Array Expr) (height : Nat) :
    M (Option Derivation) := do
  let goal := key target
  for v in seeds do addTerm v
  compile goal
  for v in seeds do
    let ty ← inferType v
    if ← isProp ty then compile ty
  for layer in [:height+1] do
    let mut cursor := 0
    while cursor < (← get).current.size do
      if cursor % 64 == 0 then checkSystem "typed saturation"
      let item := (← get).current[cursor]!
      if let some proof ← insert item goal then
        return some { proof, method := "closure", metrics := (← get).metrics }
      cursor := cursor + 1
    if (← get).next.isEmpty || layer == height then break
    modify fun s => { s with current := s.next, next := #[] }
  return none

def prove (target : Expr) (height := 3) (premises : Array Expr := #[]) :
    MetaM (Option Derivation) := do
  let seeds := (← localTerms) ++ premises
  (close target seeds height).run' {}

end UniversalProofSearch.Closure
