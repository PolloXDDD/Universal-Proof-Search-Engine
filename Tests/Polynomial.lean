import UniversalProofSearch.Polynomial
import UniversalProofSearch.Replay

open Lean UniversalProofSearch

def tests : List (String × Bool) := [
  ("∀ a b : Nat, a + b = b + a", true),
  ("∀ a b : Nat, Nat.add a b = Nat.add b a", true),
  ("∀ a b c : Nat, a * (b + c) = b * a + a * c", true),
  ("∀ a b : Nat, (a + b)^2 = a^2 + 2*a*b + b^2", true),
  ("∀ a b : Nat, Nat.succ (a + b) = 1 + b + a", true),
  ("∀ a b : Int, a*b - b*a = 0", true),
  ("∀ a b : Int, (a+b)*(a-b) = a^2 - b^2", true),
  ("∀ a b : Int, (a-b)^2 = a^2 - 2*a*b + b^2", true),
  ("∀ a b : Int, (a-b) + (b-a) = 0", true),
  ("∀ a b : Int, -(a + b) = -b + -a", true),
  ("∀ (f : Nat → Nat) (a b : Nat), f a + b + f a = b + 2 * f a", true),
  ("∀ a b : Nat, a - b + b = a", false),
  ("∀ a b : Nat, (a + b)^2 = a^2 + b^2", false),
  ("∀ a b : Int, (a-b)^2 = a^2 - b^2", false)
]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  for (goal, solved) in tests do
    let target ← elaborate env goal
    let (d, _, _) ← (underBinders target Polynomial.prove).toIO coreContext {env}
    unless d.isSome == solved do throw <| IO.userError s!"unexpected result on {goal}"
    if let some d := d then
      let artifact ← exportTerm env `ringProof goal target d.proof #[`Init]
      IO.println s!"{goal} {artifact.term.length} characters"
