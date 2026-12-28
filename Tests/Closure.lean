import UniversalProofSearch.Closure
import UniversalProofSearch.Replay

open Lean UniversalProofSearch

def solveGoal (env : Environment) (goal : String) (solvable := true) : IO Unit := do
  let target ← elaborate env goal
  let action := underBinders target fun body => Closure.prove body
  let (answer, _, _) ← action.toIO coreContext { env }
  match answer with
  | some d =>
    unless solvable do throw <| IO.userError s!"unexpected proof of {goal}"
    let artifact ← exportTerm env `result goal target d.proof #[`Init]
    IO.println s!"{goal}\n  {artifact.term}\n  {repr d.metrics}"
  | none => if solvable then throw <| IO.userError s!"could not solve {goal}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  for goal in [
    "∀ p q r : Prop, (p → q) → (q → r) → p → r",
    "∀ p q : Prop, p ∧ q → q ∧ p",
    "∀ p q : Prop, q → p ∨ q",
    "∀ p q : Prop, (p ↔ q) → q → p",
    "∀ p q : Prop, p → ¬p → q",
    "∀ (α : Type) (x y : α), x = y → y = x",
    "∀ (α : Type) (P : α → Prop) (x y : α), P y → ∃ z, P z",
    "∀ (α : Type) (P Q : α → Prop), (∀ x, P x → Q x) → ∀ x, P x → Q x",
    "∀ (p q r s t : Prop), p → (p → q) → (q → r) → (q → s) → (r → s → t) → t",
    "∀ p q r : Prop, (p → q) → (q → p) → (q → r) → p → r",
    "∀ (α : Type) (x : α), x = x"] do solveGoal env goal
  solveGoal env "∀ p q : Prop, (p → q) → (q → p) → p" false
  solveGoal env "∀ (α : Type) (x y : α), x = y" false
