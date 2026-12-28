import UniversalProofSearch.Deduction

/-!
# Ground congruence with explanations

An edge from a node to its parent carries an equality in that direction.
Path compression composes the explanations. A union enqueues only the parent
applications of the retired representative. Old signatures using a retired
root can never be queried again.
-/

namespace UniversalProofSearch.Congruence
open Lean Meta

private structure Node where
  term : Expr
  parent : Nat
  edge : Option Expr := none
  size : Nat := 1
  uses : Array Nat := #[]
  app : Option (Nat × Nat) := none
  deriving Inhabited

private structure Graph where
  ids : Std.HashMap Expr Nat := {}
  nodes : Array Node := #[]
  signatures : Std.HashMap (Nat × Nat) Nat := {}
  work : Array Nat := #[]
  merges : Nat := 0
  hits : Nat := 0
  deriving Inhabited

private abbrev M := StateRefT Graph MetaM

private def node (i : Nat) : M Node := return (← get).nodes[i]!

private def update (i : Nat) (f : Node → Node) : M Unit := do
  modify fun s => {s with nodes := s.nodes.modify i f}

private partial def intern (term : Expr) : M Nat := do
  let e := term.consumeMData
  if let some i := (← get).ids[e]? then
    modify fun s => { s with hits := s.hits + 1 }
    return i
  let components ← match e with
    | .app f a => do pure (some (← intern f, ← intern a))
    | _ => pure none
  let i := (← get).nodes.size
  let n : Node := { term := e, parent := i, app := components }
  modify fun s => { s with ids := s.ids.insert e i, nodes := s.nodes.push n }
  if let some (f,a) := components then
    update f fun v => { v with uses := v.uses.push i }
    update a fun v => { v with uses := v.uses.push i }
    modify fun s => { s with work := s.work.push i }
  return i

private partial def root (i : Nat) : M (Nat × Option Expr) := do
  let n ← node i
  if n.parent == i then return (i,none)
  let (r,p) ← root n.parent
  if r == n.parent then return (r,n.edge)
  let combined ← mkEqTrans? n.edge p
  update i fun x => { x with parent := r, edge := combined }
  return (r,combined)

private def reverseEq (h : Expr) : MetaM Expr := do
  if h.isAppOfArity ``Eq.symm 4 then return h.appArg!
  if h.isAppOfArity ``congrArg 6 && h.appArg!.isAppOfArity ``Eq.symm 4 then
    return ← mkCongrArg h.appFn!.appArg! h.appArg!.appArg!
  mkEqSymm h

private def explain (i j : Nat) : M (Option Expr) := do
  if i == j then return some (← mkEqRefl (← node i).term)
  let (a,x) ← root i
  let (b,y) ← root j
  if a != b then return none
  mkEqTrans? x (← y.mapM (fun h => liftM (reverseEq h)))

private def attach (smaller larger : Nat) (h : Expr) : M Unit := do
  let loser ← node smaller
  update smaller fun v => { v with parent := larger, edge := some h, uses := #[] }
  update larger fun v => { v with size := v.size + loser.size, uses := v.uses ++ loser.uses }
  modify fun s => { s with work := s.work ++ loser.uses, merges := s.merges + 1 }

private def unite (i j : Nat) (h : Expr) : M Unit := do
  let (a,x) ← root i
  let (b,y) ← root j
  if a == b then return
  let h ← match x with
    | some e => mkEqTrans (← reverseEq e) h
    | none => pure h
  let h ← match y with
    | some e => mkEqTrans h e
    | none => pure h
  if (← node a).size ≤ (← node b).size then attach a b h
  else attach b a (← reverseEq h)

/-- For dependent functions only congruence at the very same argument is
used. A general change of dependent argument would require transport. -/
private def propagate : M Unit := do
  let mut cursor := 0
  while cursor < (← get).work.size do
    checkSystem "congruence closure"
    let i := (← get).work[cursor]!
    cursor := cursor + 1
    let some (f,a) := (← node i).app | continue
    let key := ((← root f).1, (← root a).1)
    let some other := (← get).signatures[key]? | do
      modify fun s => { s with signatures := s.signatures.insert key i }
      continue
    if i == other || (← root i).1 == (← root other).1 then continue
    let some (g,b) := (← node other).app | continue
    if a != b then
      let type ← whnfD (← inferType (← node f).term)
      unless type.isArrow do continue
    let some fnEq ← explain f g | continue
    let some argEq ← explain a b | continue
    let proof ← mkCongr fnEq argEq
    unite i other proof

private def equality? (e : Expr) : Option (Expr × Expr) := do
  if let some (_,a,b) := e.eq? then return (a,b)
  e.iff?

private def finish (proof : Expr) : M (Option Derivation) := do
  let g ← get
  return some {
    proof, method := "congruence"
    metrics := { nodes := g.nodes.size, merged := g.merges, cacheHits := g.hits
                 applications := g.work.size }
  }

private def run (target : Expr) (facts : Array (Expr × Expr)) : M (Option Derivation) := do
  let goalId ← intern target
  let mut equations : Array (Nat × Nat × Expr) := #[]
  let mut negative : Array (Nat × Nat × Expr) := #[]
  let mut propositions : Array (Nat × Expr) := #[]
  for (t,h) in facts do
    propositions := propositions.push (← intern t, h)
    if let some (a,b) := equality? t then
      let e := if t.isAppOf ``Iff then mkApp3 (mkConst ``propext) a b h else h
      equations := equations.push (← intern a, ← intern b, e)
    if let some (_,a,b) := t.ne? then
      negative := negative.push (← intern a, ← intern b, h)
    else if let some p := t.not? then
      if let some (_,a,b) := p.eq? then
        negative := negative.push (← intern a, ← intern b, h)
  -- All subterms have been interned before the first union.
  for (a,b,h) in equations do unite a b h
  propagate
  if let some (a,b) := equality? target then
    if let some h ← explain (← intern a) (← intern b) then
      if target.isAppOf ``Iff then return ← finish (← mkIffOfEq h)
      return ← finish h
  for (t,h) in propositions do
    if let some eq ← explain t goalId then return ← finish (← mkEqMP eq h)
  for (a,b,h) in negative do
    if let some eq ← explain a b then return ← finish (← mkFalseElim target (mkApp h eq))
  return none

def prove (target : Expr) (premises : Array Expr := #[]) : MetaM (Option Derivation) := do
  let mut facts := #[]
  let mut hasEq := false
  for p in (← localTerms) ++ premises do
    let t := (← inferType p).consumeMData
    if ← isProp t then
      facts := facts.push (t,p)
      hasEq := hasEq || (equality? t).isSome || t.ne?.isSome || t.not?.isSome
  unless hasEq do return none
  (run target facts).run' {}

end UniversalProofSearch.Congruence
