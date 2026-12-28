import UniversalProofSearch.Exhaustive

open Lean UniversalProofSearch Exhaustive

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Std }] {} (loadExts := true)
  let symbols := Thunk.mk fun _ => alphabet env
  for (goal, solved) in [
    ("∀ p : Prop, p → p", true),
    ("∀ p q : Prop, p → q → p", true),
    ("∀ p q : Prop, (p → q) → p → q", true),
    ("∀ p q : Prop, p → q", false)] do
    let t ← elaborate env goal
    let p : Problem := { env, name := `exhaustiveProof, type := t, symbols }
    let serial ← search p { maxSize := some 9 }
    let parallel ← search p { maxSize := some 9, jobs := 3 }
    unless serial.hit.isSome == solved && serial.hit.map (·.address) == parallel.hit.map (·.address) do
      throw <| IO.userError s!"unexpected result on {goal}"
    if let some hit := serial.hit then
      IO.println s!"{goal} at {repr hit.address} after {serial.stats.visited} ranks"
    else
      unless serial.stats.visited - serial.stats.retried == 6918 &&
          parallel.stats.visited - parallel.stats.retried == 6918 &&
          serial.stats.retried == parallel.stats.retried do
        throw <| IO.userError s!"lost or repeated ranks {repr serial.stats} {repr parallel.stats} {repr serial.retry}"
      IO.println s!"{goal} is unknown after {parallel.stats.visited} ranks"
