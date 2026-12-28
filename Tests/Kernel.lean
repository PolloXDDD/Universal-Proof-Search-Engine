import UniversalProofSearch.Kernel

open Lean UniversalProofSearch

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Std }] {} (loadExts := true)
  let target ← elaborate env "∀ p : Prop, p → p"
  let code : Certificate := .intro (.intro (.var 0))
  let some decoded := Certificate.decode code.encode | throw <| IO.userError "decode failed"
  let .ok proof := decoded.interpret (Thunk.mk fun _ => #[]) 100 0 (some target)
    | throw <| IO.userError "interpretation failed"
  let .ok checked := checkTerm env `identityProof target proof
    | throw <| IO.userError "kernel rejection"
  let axioms ← audit checked `identityProof
  unless axioms.isEmpty do throw <| IO.userError "unexpected axiom"
  let neg ← elaborate env "∀ p q : Prop, p → q"
  if (checkTerm env `invalidProof neg proof).isOk then
    throw <| IO.userError "kernel accepted a mismatched target"
  let bad := mkApp2 (mkConst ``sorryAx [.zero]) target (mkConst ``false)
  let .ok dirty := checkTerm env `badProof target bad
    | throw <| IO.userError "could not construct audit fixture"
  let caught ← try
    let _ ← audit dirty `badProof
    pure false
  catch _ => pure true
  unless caught do throw <| IO.userError "placeholder was not rejected"
  let names := alphabet env
  IO.println s!"Kernel and audit checks passed with {names.size} symbols."
