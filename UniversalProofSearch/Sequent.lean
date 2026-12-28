import UniversalProofSearch.Deduction

/-!
# Focused proof reconstruction with reusable open terms

Each proposition gets a formal proof variable. A cache entry records only the
variables occurring in its open proof. The same entry applies to any sequent
whose assumption mask contains that support. Failed sequents are cached only
at their exact masks. Rules use the contraction-free implication cases of
Dyckhoff's calculus. The classical reconstruction starts from the negated
target and asks for a constructive proof of absurdity.
-/

namespace UniversalProofSearch.Sequent
open Lean Meta

private inductive Shape where
  | atom | top | bot
  | pair (a b : Nat)
  | disj (a b : Nat)
  | arr (a b : Nat)
  deriving Inhabited

private structure Formula where
  type : Expr
  slot : Expr
  shape : Shape
  deriving Inhabited

private structure Lemma where
  needed : Nat
  proof : Expr
  deriving Inhabited

private structure Database where
  ids : Std.HashMap Expr Nat := {}
  variables : Std.HashMap FVarId Nat := {}
  forms : Array Formula := #[]
  learned : Std.HashMap Nat (Array Lemma) := {}
  failed : Std.HashSet (Nat × Nat) := {}
  visits : Nat := 0
  reused : Nat := 0
  derived : Nat := 0
  deriving Inhabited

private abbrev M := StateRefT Database MetaM
private abbrev Search := Nat → Nat → M (Option Expr)

private def ins (Γ i : Nat) := Γ ||| (1 <<< i)
private def del (Γ i : Nat) := Γ ^^^ (1 <<< i)
private def arrow (a b : Expr) := Expr.forallE `_ a b .default
private def entry (id : Nat) : M Formula := return (← get).forms[id]!

private partial def intern (t : Expr) : M Nat := do
  let t := t.consumeMData.headBeta
  if let some id := (← get).ids[t]? then return id
  let shape ← do
    if t.isConstOf ``True then pure Shape.top
    else if t.isConstOf ``False then pure Shape.bot
    else if let some (a,b) := t.and? then pure (.pair (← intern a) (← intern b))
    else if t.isAppOfArity ``Or 2 then pure (.disj (← intern t.appFn!.appArg!) (← intern t.appArg!))
    else if let some (a,b) := t.iff? then equiv a b
    else if let some (α,a,b) := t.eq? then
      if α == mkSort .zero then equiv a b else pure .atom
    else if let some a := t.not? then pure (.arr (← intern a) (← intern (mkConst ``False)))
    else if let some (a,b) := t.arrow? then
      if ← isProp a then pure (.arr (← intern a) (← intern b)) else pure .atom
    else pure .atom
  let f ← mkFreshFVarId
  let i := (← get).forms.size
  modify fun s => { s with
    ids := s.ids.insert t i, variables := s.variables.insert f i
    forms := s.forms.push ⟨t, mkFVar f, shape⟩ }
  return i
where
  equiv (a b : Expr) : M Shape :=
    return .pair (← intern (arrow a b)) (← intern (arrow b a))

private def implication (a b : Nat) : M Nat :=
  return ← intern (arrow (← entry a).type (← entry b).type)

private def bind (i : Nat) (proof : Expr) : M Expr := do
  let f ← entry i
  let body := proof.abstract #[f.slot]
  return .lam (if body.hasLooseBVar 0 then `h else `_unused) f.type body .default

private def plug (i : Nat) (v term : Expr) : M Expr :=
  return term.replaceFVar (← entry i).slot v

private def pair (type a b : Expr) : Expr := Id.run do
  if let some (p,q) := type.and? then return mkApp4 (mkConst ``And.intro) p q a b
  if let some (p,q) := type.iff? then return mkApp4 (mkConst ``Iff.intro) p q a b
  let some (_,p,q) := type.eq? | unreachable!
  return mkApp3 (mkConst ``propext) p q (mkApp4 (mkConst ``Iff.intro) p q a b)

private def project (f : Formula) : Expr × Expr := Id.run do
  if let some (p,q) := f.type.and? then
    return (mkApp3 (mkConst ``And.left) p q f.slot, mkApp3 (mkConst ``And.right) p q f.slot)
  let (p,q,h) := if let some (p,q) := f.type.iff? then (p,q,f.slot)
    else Id.run do
      let some (_,p,q) := f.type.eq? | unreachable!
      return (p,q,mkApp3 (mkConst ``Eq.to_iff) p q f.slot)
  return (mkApp3 (mkConst ``Iff.mp) p q h, mkApp3 (mkConst ``Iff.mpr) p q h)

private def inject (left : Bool) (t v : Expr) : Expr :=
  let decl := if left then ``Or.inl else ``Or.inr
  mkApp3 (mkConst decl) t.appFn!.appArg! t.appArg! v

private def extend (go : Search) (Γ g i : Nat) (v : Expr) : M (Option Expr) := do
  let some p ← go (ins Γ i) g | return none
  return some (← plug i v p)

private def extendTwo (go : Search) (Γ g a b : Nat) (x y : Expr) : M (Option Expr) := do
  let some p ← go (ins (ins Γ a) b) g | return none
  return some (p.replaceFVars #[(← entry a).slot, (← entry b).slot] #[x, y])

private def expand (go : Search) (Γ goal : Nat) : M (Option Expr) := do
  let g ← entry goal
  if Γ.testBit goal then return some g.slot
  match g.shape with
  | .top => return some (mkConst ``True.intro)
  | .arr a b =>
    let some h ← go (ins Γ a) b | return none
    return some (← bind a h)
  | .pair a b =>
    let some x ← go Γ a | return none
    let some y ← go Γ b | return none
    return some (pair g.type x y)
  | _ => pure ()
  let mut choices := #[]
  let mut cases := #[]
  for i in [:(← get).forms.size] do
    unless Γ.testBit i do continue
    let f ← entry i
    let rest := del Γ i
    match f.shape with
    | .bot => return some (mkApp2 (mkConst ``False.elim [.zero]) g.type f.slot)
    | .pair a b =>
      let (x,y) := project f
      return ← extendTwo go rest goal a b x y
    | .disj a b => cases := cases.push (i,a,b)
    | .arr a b =>
      let domain ← entry a
      if Γ.testBit a then return ← extend go rest goal b (mkApp f.slot domain.slot)
      match domain.shape with
      | .top => return ← extend go rest goal b (mkApp f.slot (mkConst ``True.intro))
      | .pair x y =>
        let curried ← implication x (← implication y b)
        let arg := pair domain.type (← entry x).slot (← entry y).slot
        let v ← bind x (← bind y (mkApp f.slot arg))
        return ← extend go rest goal curried v
      | .disj x y =>
        let fx ← bind x (mkApp f.slot (inject true domain.type (← entry x).slot))
        let fy ← bind y (mkApp f.slot (inject false domain.type (← entry y).slot))
        return ← extendTwo go rest goal (← implication x b) (← implication y b) fx fy
      | .arr x y => choices := choices.push (i,x,y,b)
      | _ => pure ()
    | _ => pure ()
  if let some (i,a,b) := cases[0]? then
    let rest := del Γ i
    let some pa ← go (ins rest a) goal | return none
    let some pb ← go (ins rest b) goal | return none
    let elim := mkApp6 (mkConst ``Or.elim) (← entry a).type (← entry b).type g.type
      (← entry i).slot (← bind a pa) (← bind b pb)
    return some elim
  -- Only non-invertible rules remain. Enumerate every admissible last rule.
  if let .disj a b := g.shape then
    if let some p ← go Γ a then return some (inject true g.type p)
    if let some p ← go Γ b then return some (inject false g.type p)
  for (i,x,y,b) in choices do
    let rest := del Γ i
    let yb ← implication y b
    let some py ← go (ins (ins rest yb) x) y | continue
    let some pg ← go (ins rest b) goal | continue
    let f := (← entry i).slot
    let shortcut ← bind y (mkApp f (← bind x (← entry y).slot))
    let premise ← plug yb shortcut (← bind x py)
    return some (← plug b (mkApp f premise) pg)
  return none

/-- Cache a proof by the assumptions it actually uses. Extra assumptions
never require weakening the proof term explicitly. -/
private partial def search (Γ goal : Nat) : M (Option Expr) := do
  checkSystem "sequent reconstruction"
  let db ← get
  if db.failed.contains (Γ,goal) then
    modify fun s => { s with reused := s.reused + 1 }
    return none
  for lem in db.learned.getD goal #[] do
    if lem.needed &&& Γ == lem.needed then
      modify fun s => { s with reused := s.reused + 1 }
      return some lem.proof
  modify fun s => { s with visits := s.visits + 1 }
  let some h ← expand search Γ goal | do
    modify fun s => { s with failed := s.failed.insert (Γ,goal) }
    return none
  let mut support := 0
  for id in (collectFVars {} h).fvarIds do
    if let some i := (← get).variables[id]? then support := ins support i
  unless support &&& Γ == support do throwError "escaped sequent variable"
  let lem : Lemma := ⟨support, h⟩
  modify fun s => { s with
    learned := s.learned.alter goal (fun old => some ((old.getD #[]).push lem))
    derived := s.derived + 1 }
  return some h

private def run (target : Expr) (premises : Array Expr) (classical : Bool) :
    M (Option Derivation) := do
  let mut Γ := 0
  let mut slots := #[]
  let mut values := #[]
  for p in (← localTerms) ++ premises do
    let t ← inferType p
    if ← isProp t then
      let i ← intern t
      if Γ.testBit i then continue
      Γ := ins Γ i
      slots := slots.push (← entry i).slot
      values := values.push p
  let result ← do
    if classical then
      let ng ← intern (mkNot target)
      let some h ← search (ins Γ ng) (← intern (mkConst ``False)) | pure none
      pure (some (mkApp2 (mkConst ``Classical.byContradiction) target (← bind ng h)))
    else search Γ (← intern target)
  let some term := result | return none
  let db ← get
  return some {
    proof := ← Core.betaReduce (term.replaceFVars slots values)
    method := if classical then "classical" else "sequent"
    metrics := { nodes := db.forms.size, rules := db.visits, facts := db.derived, cacheHits := db.reused }
  }

def prove (target : Expr) (premises : Array Expr := #[]) (classical := false) :
    MetaM (Option Derivation) :=
  (run target premises classical).run' {}

end UniversalProofSearch.Sequent
