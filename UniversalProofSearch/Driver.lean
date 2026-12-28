import UniversalProofSearch.Exhaustive
import UniversalProofSearch.Replay
import UniversalProofSearch.Exact

namespace UniversalProofSearch
open Lean

structure Session where
  env : Environment
  imports : Array Name
  symbols : Thunk (Array Name)

def Session.load (imports : Array Name) : IO Session := do
  initSearchPath (← findSysroot)
  let modules := imports.map fun m => ({ module := m } : Import)
  let env ← importModules modules {} (loadExts := true) (leakEnv := true)
  let env := env.setMainModule `GeneratedProof
  return ⟨env, imports, Thunk.mk fun _ => alphabet env⟩

structure Settings extends ExactConfig where
  maxSize : Option Nat := some 10
  jobs : Nat := 1
  timeoutMs : Option Nat := none
  deriving Inhabited

structure Request where
  goal : String
  name : String := "generatedProof"
  deriving ToJson

instance : FromJson Request where
  fromJson? j := do
    let goal ← j.getObjValAs? String "goal"
    let name ← j.getObjValAs? (Option String) "name"
    return ⟨goal, name.getD "generatedProof"⟩

structure Timing where
  elaborateUs : Nat := 0
  searchUs : Nat := 0
  verifyUs : Nat := 0
  deriving ToJson, Inhabited

structure Answer where
  status : String
  method : String
  timing : Timing
  metrics : Metrics := {}
  enumeration : Exhaustive.Stats := {}
  address : Option Exhaustive.Address := none
  artifact : Option Artifact := none
  deriving Inhabited

def Answer.json (r : Answer) (req : Request) : Json := Json.mkObj [
  ("status", toJson r.status), ("name", toJson req.name), ("goal", toJson req.goal),
  ("method", toJson r.method), ("timing", toJson r.timing),
  ("metrics", toJson r.metrics), ("enumeration", toJson r.enumeration), ("address", toJson r.address),
  ("source", toJson (r.artifact.map (·.source))),
  ("proof", toJson (r.artifact.map (·.term))),
  ("axioms", toJson (r.artifact.map fun a => a.axioms.map Name.toString))]

def solve (session : Session) (cfg : Settings) (req : Request) : IO Answer := do
  if !validIdentifier req.name then
    throw <| IO.userError "expected one simple Lean identifier for the theorem name"
  let name := Name.mkSimple req.name
  if session.env.contains name then throw <| IO.userError s!"'{name}' is already declared"
  let start ← IO.monoNanosNow
  let target ← elaborate session.env req.goal
  let beginSearch ← IO.monoNanosNow
  let deadlineMs := cfg.timeoutMs.map fun ms => beginSearch / 1000000 + ms
  if cfg.engine != .enumeration && cfg.timeoutMs != some 0 then
    let (derivation, _, _) ← (deduce target cfg.toExactConfig).toIO coreContext { env := session.env }
    if let some d := derivation then
      let stop ← IO.monoNanosNow
      let artifact ← exportTerm session.env name req.goal target d.proof session.imports
      return {
        status := "proved", method := d.method, metrics := d.metrics
        timing := ⟨(beginSearch - start) / 1000, (stop - beginSearch) / 1000,
                   ((← IO.monoNanosNow) - stop) / 1000⟩
        artifact := some artifact
      }
    if !cfg.engine.enumerates then
      return {
        status := "unknown", method := "deduction",
        timing := ⟨(beginSearch - start) / 1000, ((← IO.monoNanosNow) - beginSearch) / 1000, 0⟩}
  let raw ← Exhaustive.search {
    env := session.env, symbols := session.symbols, name, type := target
  } { maxSize := cfg.maxSize, jobs := cfg.jobs, deadlineMs }
  let stop ← IO.monoNanosNow
  let timing : Timing := {
    elaborateUs := (beginSearch - start) / 1000
    searchUs := (stop - beginSearch) / 1000
  }
  let some hit := raw.hit | return {
    status := if raw.timedOut then "timeout" else "unknown"
    method := "enumeration", timing, enumeration := raw.stats }
  let artifact ← exportTerm session.env name req.goal target hit.proof session.imports
  return {
    status := "proved", method := "enumeration", enumeration := raw.stats
    timing := { timing with verifyUs := ((← IO.monoNanosNow) - stop) / 1000 }
    address := some hit.address, artifact := some artifact
  }

end UniversalProofSearch
