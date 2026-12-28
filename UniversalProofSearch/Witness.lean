import UniversalProofSearch.Linear

/-!
# Witness construction

Equality boundaries are solved by exact division in a polynomial basis.
The finite constructor grammar uses the field types obtained after each
application. All witnesses go back through the same proof checker.
-/
namespace UniversalProofSearch.Witness
open Lean Meta Polynomial

private def number (d : Domain) (z : Int) :=
  if d == .nat then mkNatLit z.natAbs else mkIntLit z

/-- Exact integer roots of a nonnegative monomial. The upper endpoint
has strictly more bits than any possible root. -/
def root? (n power : Nat) : Option Nat := Id.run do
  if power == 0 then return none
  if n ≤ 1 || power == 1 then return some n
  if power > n.log2 then return none
  let mut lo := 1
  let mut hi := 2 ^ (n.log2 / power + 1)
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if mid ^ power ≤ n then lo := mid else hi := mid
  return if lo ^ power == n then some lo else none

private def singlePower? (m : Mon) (i : Nat) : Option Nat := do
  let .mult p .unit := m | none
  guard (p.x == i)
  return p.k

/-- Isolate the witness variable in a normalized equality. Every other
monomial must be independent of the witness. Natural coefficients cannot
become negative. Binomial equations also give exact higher roots. -/
private def isolate (d : Domain) (x : Expr) (p : Poly) (s : Symbols) :
    MetaM (Array Expr) := do
  let some i := s.ids[x]? | return #[]
  let mut a := (0 : Int)
  let mut exponent := 0
  let mut other := #[]
  let mut rest := p
  while let .add k m tail := rest do
    if let some degree := singlePower? m i then
      if exponent != 0 then return #[]
      a := k
      exponent := degree
    else
      let some v ← Linear.factors s.vars m | return #[]
      if v.containsFVar x.fvarId! then return #[]
      other := other.push (k, v)
    rest := tail
  let .num b := rest | return #[]
  if a == 0 || b % a != 0 then return #[]
  let c := -b / a
  if d == .nat && c < 0 then return #[]
  if exponent > 1 then
    if !other.isEmpty || (c < 0 && exponent % 2 == 0) then return #[]
    let some n := root? c.natAbs exponent | return #[]
    if c < 0 then return #[mkIntLit (-(n : Int))]
    if d == .int && exponent % 2 == 0 then return #[mkIntLit n, mkIntLit (-(n : Int))]
    return #[number d n]
  let mut result := none
  for (k, v) in other do
    if k % a != 0 then return #[]
    let weight := -k / a
    if d == .nat && weight < 0 then return #[]
    let term ← if weight == 1 then pure v else mkMul (number d weight) v
    result ← match result with
      | some prev => some <$> mkAdd prev term
      | none => pure (some term)
  let some val := result | return #[number d c]
  if c == 0 then return #[val]
  return #[← mkAdd val (number d c)]

/-- A strict comparison on a discrete domain has its boundary at distance
one. In a conjunction the proof must still meet all the other constraints. -/
private partial def boundaries (x body : Expr) : MetaM (Array Expr) := do
  let body := body.consumeMData
  if body.isAppOfArity ``And 2 || body.isAppOfArity ``Or 2 then
    return (← boundaries x body.appFn!.appArg!) ++ (← boundaries x body.appArg!)
  if let some (_,a,b) := body.eq? then
    if a == x && !b.containsFVar x.fvarId! then return #[b]
    if b == x && !a.containsFVar x.fvarId! then return #[a]
  if let some (a,b) := body.iff? then
    if a == x && !b.containsFVar x.fvarId! then return #[b]
    if b == x && !a.containsFVar x.fvarId! then return #[a]
  let some (d,rel,a,b) := Linear.relation? body | return #[]
  let lhs ← if rel == .lt then mkAdd a (number d 1) else pure a
  let (u,v,s) ← encodePair d lhs b
  let some poly := normalized? (.sub u v) | return #[]
  isolate d x poly s

private structure Terms where
  known : Array (Expr × Expr)
  memo : Std.HashMap (Expr × Nat) (Array Expr) := {}
  deriving Inhabited

private abbrev M := StateRefT Terms MetaM

/-- Enumerate constructor trees of at most the specified depth, together
with data already available in the telescope. Indices are checked after
all fields have been instantiated. -/
private partial def generate (type : Expr) (depth : Nat) : M (Array Expr) := do
  let key := (type, depth)
  if let some xs := (← get).memo[key]? then return xs
  checkSystem "witness constructors"
  let mut result := #[]
  for (t,a) in (← get).known do
    if ← isDefEqGuarded type t then result := result.push a
  if depth > 0 then
    let ty ← whnfD type
    if let some name := ty.getAppFn.constName? then
      if let some (.inductInfo info) := (← getEnv).find? name then
        let params := ty.getAppArgs.extract 0 info.numParams
        for ctor in info.ctors do
          let c := mkAppN (mkConst ctor ty.getAppFn.constLevels!) params
          let mut openTerms := #[c]
          while !openTerms.isEmpty do
            checkSystem "witness constructor fields"
            let mut next := #[]
            for v in openTerms do
              let t ← inferType v
              if let .forallE _ field _ _ := t then
                for arg in ← generate field (depth-1) do
                  next := next.push (mkApp v arg)
              else if ← isDefEqGuarded type t then
                result := result.push v
            openTerms := next
  modify fun s => { s with memo := s.memo.insert key result }
  return result

private def makeKnown (premises : Array Expr) : MetaM Terms := do
  let mut known := #[]
  for x in (← localTerms) ++ premises do known := known.push (← inferType x, x)
  return {known}

/-- Invert a first-order pattern against a fact. Repeated occurrences of
the same hole must agree. Values cannot escape a binding context. -/
private partial def invert (x pattern actual : Expr) (val : Option Expr := none) :
    Option (Option Expr) := do
  let p := pattern.consumeMData
  let t := actual.consumeMData
  if p == x then
    guard (!t.hasLooseBVars)
    if let some old := val then guard (old == t)
    return some t
  if p == t then return val
  if p.isApp && t.isApp then
    return ← invert x p.appArg! t.appArg! (← invert x p.appFn! t.appFn! val)
  if (p.isForall && t.isForall) || (p.isLambda && t.isLambda) then
    return ← invert x p.bindingBody! t.bindingBody! (← invert x p.bindingDomain! t.bindingDomain! val)
  none

private partial def matchesFrom (x body : Expr) (facts : Array (Expr × Expr)) :
    MetaM (Array Expr) := do
  let mut result := #[]
  for (t,_) in facts do
    if let some (some v) := invert x body t then
      if ← isDefEqGuarded (← inferType x) (← inferType v) then result := result.push v
  if body.isAppOfArity ``And 2 || body.isAppOfArity ``Or 2 then
    result := result ++ (← matchesFrom x body.appFn!.appArg! facts)
    result := result ++ (← matchesFrom x body.appArg! facts)
  return result

private partial def natCtor? (e : Expr) : Option Nat := do
  if e.isConstOf ``Nat.zero then return 0
  if e.isAppOfArity ``Nat.succ 1 then return (← natCtor? e.appArg!) + 1
  e.rawNatLit?

private def canonical (e : Expr) : Expr := Id.run do
  if let some n := natCtor? e then return mkNatLit n
  if e.isAppOfArity ``Int.ofNat 1 then
    if let some n := natCtor? e.appArg! then return mkIntLit n
  if e.isAppOfArity ``Int.negSucc 1 then
    if let some n := natCtor? e.appArg! then return mkIntLit (.negSucc n)
  return e

/-- Produce a proof by supplying a witness and discharging the instantiated
predicate. The size bound only affects this auxiliary search. -/
def prove (goal : Expr) (discharge : Expr → MetaM (Option Derivation))
    (premises : Array Expr) (height numericBound : Nat) : MetaM (Option Derivation) := do
  unless goal.isAppOfArity ``Exists 2 do return none
  let α := goal.appFn!.appArg!
  let p := goal.appArg!
  let terms ← makeKnown premises
  let derived ← withLocalDeclD `z α fun x => do
    let b ← Core.betaReduce (mkApp p x)
    return (← matchesFrom x b terms.known) ++ (← boundaries x b)
  let mut seen : Std.HashSet Expr := {}
  let mut checked := 0
  let mut merged := 0
  let phases := if (domain? α).isSome then 3 + numericBound else 2
  for phase in [:phases] do
    let candidates ← if phase == 0 then pure derived
      else if phase == 1 then (generate α height).run' terms
      else do
        let some d := domain? α | pure #[]
        let n := phase-2
        if d == .int && n != 0 then pure #[mkIntLit n, mkIntLit (-(n : Int))]
        else pure #[number d n]
    for candidate in candidates do
      checkSystem "existential witnesses"
      let w := canonical candidate
      if seen.contains w then
        merged := merged + 1
        continue
      seen := seen.insert w
      let body ← Core.betaReduce (mkApp p w)
      checked := checked + 1
      let mut found : Option Derivation := none
      if !body.hasFVar then
        if let some proof ← reflexivity body then
          found := some { proof, method := "reflexivity" }
        else if let some dec ← observing? (mkDecide body) then
          if ← isDefEqGuarded dec (mkConst ``Bool.false) then continue
      if found.isNone then found ← discharge body
      let some h := found | continue
      let proof := mkApp4 (mkConst ``Exists.intro goal.getAppFn.constLevels!) α p w h.proof
      return some {
        proof, method := "witness"
        metrics := { h.metrics with
          applications := checked, merged := h.metrics.merged + merged
          rules := h.metrics.rules + 1 }
      }
  return none

end UniversalProofSearch.Witness
