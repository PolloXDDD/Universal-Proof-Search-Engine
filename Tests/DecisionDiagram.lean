import UniversalProofSearch.DecisionDiagram
import UniversalProofSearch.Replay

open Lean UniversalProofSearch

def goals := [
    "∀ p : Prop, p ∨ ¬p",
    "∀ p q : Prop, p ∧ q ↔ q ∧ p",
    "∀ p q : Prop, ¬(p ∨ q) ↔ ¬p ∧ ¬q",
    "∀ p q : Prop, ((p → q) → p) → p",
    "∀ p q : Prop, (p → q) ↔ (¬q → ¬p)",
    "∀ p q r : Prop, (p ∨ q → r) ↔ (p → r) ∧ (q → r)",
    "∀ p q r : Prop, (p ↔ q) → (q ↔ r) → (p ↔ r)",
    "∀ p q : Prop, (p ∧ q) = (q ∧ p)",
    "∀ p q : Prop, (p = q) → (q = p)",
    "∀ p q r : Prop, p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r)",
    "∀ p : Prop, (p ↔ False) ↔ ¬p",
    "∀ p q : Prop, ((p → q) ∧ p) → q",
    "∀ p q r : Prop, (p ∨ q) → (p → r) → (q → r) → r",
    "∀ p q : Prop, p → q → (p ↔ q)",
    "∀ p q : Prop, (p ∨ q) → (¬p → q)"]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true) (leakEnv := true)
  for goal in goals do
    let target ← elaborate env goal
    let action := underBinders target fun body => DecisionDiagram.prove body
    let (answer, _, _) ← action.toIO coreContext { env }
    let some d := answer | throw <| IO.userError s!"missing proof of {goal}"
    let art ← exportTerm env `result goal target d.proof
    IO.println s!"{goal} {d.metrics.nodes} nodes, {art.term.length} characters, {art.term.take 20}"
  for goal in ["∀ p q : Prop, p → q", "False", "∀ p q : Prop, p ∧ q ↔ p ∨ q"] do
    let target ← elaborate env goal
    let (r, _, _) ← (underBinders target fun b => DecisionDiagram.prove b).toIO coreContext { env }
    unless r.isNone do throw <| IO.userError s!"unexpected success for {goal}"
