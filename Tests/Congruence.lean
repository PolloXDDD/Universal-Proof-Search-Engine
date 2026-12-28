import UniversalProofSearch.Congruence
import UniversalProofSearch.Replay

open Lean UniversalProofSearch

def tests : List (String × Bool) := [
  ("∀ a b c : Nat, a = b → b = c → a = c", true),
  ("∀ (α : Type) (f : α → α) (a b : α), a = b → f (f a) = f (f b)", true),
  ("∀ (f g : Nat → Nat) (a b : Nat), a = b → g = f → f a = g b", true),
  ("∀ (f : Nat → Nat → Nat) (a b : Nat), b = a → f a b = f b a", true),
  ("∀ (f : Nat → Nat) (a b c : Nat), f a = b → a = c → f c = b", true),
  ("∀ (f : Nat → Nat) (a b : Nat), a = b → f a ≠ f b → False", true),
  ("∀ (P : Nat → Prop) (x y : Nat), x = y → P x → P y", true),
  ("∀ (P Q : Nat → Prop) (x y : Nat), x = y → P = Q → (P x ↔ Q y)", true),
  ("∀ (P : Prop → Prop) (a b : Prop), (a ↔ b) → P a → P b", true),
  ("∀ (f : Nat → Nat) (a b : Nat), f a = f b → a = b", false),
  ("∀ (f : Nat → Nat) (a b : Nat), f a = b → f b = a", false),
  ("∀ a b c d : Nat, a = b → c = d → a = d", false)
]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  for (goal, solved) in tests do
    let target ← elaborate env goal
    let (d, _, _) ← (underBinders target fun b => Congruence.prove b).toIO coreContext {env}
    unless d.isSome == solved do throw <| IO.userError s!"unexpected result on {goal}"
    if let some d := d then
      let artifact ← exportTerm env `ccProof goal target d.proof #[`Init]
      IO.println artifact.term
