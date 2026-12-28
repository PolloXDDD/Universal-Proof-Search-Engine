import UniversalProofSearch.Kernel

/-!
# Parallel, exhaustive search

Ranks in a layer are independent. A worker receives one residue class and a
private retry list. The coordinator waits at a layer boundary and chooses the
least successful address, independent of thread scheduling. Definitive failures
are retired. Only resource failures need a larger allowance on the next pass.
-/

namespace UniversalProofSearch.Exhaustive
open Lean

structure Address where
  size : Nat
  rank : Nat
  deriving Repr, Inhabited, BEq, Ord, ToJson

structure Config where
  maxSize : Option Nat := some 10
  jobs : Nat := 1
  deadlineMs : Option Nat := none
  initialHeartbeats : Nat := 2000
  deriving Inhabited

structure Stats where
  visited : Nat := 0
  decoded : Nat := 0
  checked : Nat := 0
  retried : Nat := 0
  deferred : Nat := 0
  workers : Nat := 0
  deriving Repr, Inhabited, ToJson

def Stats.add (a b : Stats) : Stats := {
  visited := a.visited + b.visited
  decoded := a.decoded + b.decoded
  checked := a.checked + b.checked
  retried := a.retried + b.retried
  deferred := a.deferred + b.deferred
  workers := max a.workers b.workers
}

structure Hit where
  address : Address
  proof : Expr
  deriving Inhabited

structure Result where
  hit : Option Hit := none
  stats : Stats := {}
  retry : Array Address := #[]
  timedOut : Bool := false
  deriving Inhabited

structure Problem where
  env : Environment
  name : Name
  type : Expr
  symbols : Thunk (Array Name)

/-- The kernel has no role in decoding unknown addresses. -/
def readAt (layers : Array (Block Tree)) (a : Address) : Option Certificate := do
  let b ← layers[a.size]?
  guard (a.rank < b.count)
  Certificate.decode (b.atRank a.rank)

private def expired (deadline : Option Nat) : IO Bool := do
  let some d := deadline | return false
  return (← IO.monoMsNow) ≥ d

private def checkOne (p : Problem) (a : Address) (c : Certificate) (fuel : Nat)
    (out : Result) : IO Result := do
  let defer := fun (s : Result) =>
    { s with retry := s.retry.push a, stats.deferred := s.stats.deferred + 1 }
  match c.interpret p.symbols fuel 0 (some p.type) with
  | .error .malformed => return out
  | .error .resource => return defer out
  | .ok value =>
    unless validArities p.env value do return out
    let out := { out with stats.checked := out.stats.checked + 1 }
    match checkTerm p.env p.name p.type value fuel (512 + fuel) with
    | .error e => return if transient e then defer out else out
    | .ok checked =>
      try
        let _ ← audit checked p.name
        return { out with hit := some ⟨a, value⟩ }
      catch _ =>
        -- A proof with a forbidden dependency cannot be a certificate.
        return out

private def stripe (p : Problem) (cfg : Config) (table : Array (Block Tree))
    (old : Array Address) (stage start stride : Nat) : IO Result := do
  let total := old.size + table[stage]!.count
  let fuel := (cfg.initialHeartbeats + 1) * (stage + 1)
  let mut cursor := start
  let mut out : Result := { stats.workers := stride }
  while cursor < total do
    if out.stats.visited % 128 == 0 && (← expired cfg.deadlineMs) then
      return { out with timedOut := true }
    let retry := cursor < old.size
    let a := if retry then old[cursor]! else Address.mk stage (cursor - old.size)
    out := { out with stats.visited := out.stats.visited + 1,
                      stats.retried := out.stats.retried + if retry then 1 else 0 }
    if let some c := readAt table a then
      out := { out with stats.decoded := out.stats.decoded + 1 }
      out ← checkOne p a c fuel out
      if out.hit.isSome then return out
    cursor := cursor + stride
  return out

private def merge (a b : Result) : Result := {
  hit := match a.hit, b.hit with
    | some x, some y => some (if compare x.address y.address == .lt then x else y)
    | none, other | other, none => other
  stats := a.stats.add b.stats
  retry := a.retry ++ b.retry
  timedOut := a.timedOut || b.timedOut
}

/-- Execute one finite stage, including retries from earlier stages. -/
def runStage (p : Problem) (cfg : Config) (table : Array (Block Tree))
    (old : Array Address) (stage : Nat) : IO Result := do
  let width := old.size + table[stage]!.count
  let jobs := min (max 1 cfg.jobs) width
  if jobs ≤ 1 then return ← stripe p cfg table old stage 0 1
  let mut tasks := #[]
  for r in [1:jobs] do
    tasks := tasks.push (← IO.asTask (stripe p cfg table old stage r jobs))
  let mut out ← stripe p cfg table old stage 0 jobs
  for task in tasks do
    out := merge out (← IO.ofExcept task.get)
  return { out with retry := out.retry.qsort fun a b => compare a b == .lt }

/-- `maxSize := none` starts the unbounded semidecision procedure. -/
def search (p : Problem) (cfg : Config := {}) : IO Result := do
  let mut table : Array (Block Tree) := #[]
  let mut out : Result := {}
  let mut n := 0
  repeat
    if let some cap := cfg.maxSize then
      if n > cap then return out
    if ← expired cfg.deadlineMs then return { out with timedOut := true }
    let layer := if n == 0 then Block.single Tree.leaf else Enumeration.splits table (n - 1) n
    table := table.push layer
    let result ← runStage p cfg table out.retry n
    out := { result with stats := out.stats.add result.stats }
    if out.hit.isSome || out.timedOut then return out
    n := n + 1
  return out

end UniversalProofSearch.Exhaustive
