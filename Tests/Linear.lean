import UniversalProofSearch.Linear
import UniversalProofSearch.Replay

open Lean UniversalProofSearch

def tests : List (String × Bool) := [
  ("∀ n : Nat, n < n + 1", true),
  ("∀ n m : Nat, n ≤ n + m", true),
  ("∀ a b c : Nat, a ≤ b → b < c → a < c", true),
  ("∀ a b : Nat, 2*a + 3*b ≤ 9 → a + b ≤ 5", true),
  ("∀ a b : Nat, 2*a + 1 = 2*b + 1 → a = b", true),
  ("∀ x y : Int, x + 2 ≤ y → 3*x + 4 < 3*y", true),
  ("∀ x y : Int, 3*x + 2*y ≤ 5 → -x + y ≤ 0 → y ≤ 1", true),
  ("∀ a b : Int, 2*a ≤ b → b ≤ 2*a → b = a + a", true),
  ("∀ n : Int, 0 ≤ n^2", true),
  ("∀ x : Int, x ≤ x*x + x", true),
  ("∀ x y : Nat, x*x ≤ x*x + y*y", true),
  ("∀ x y : Int, x ≥ y → ¬ (x ≤ y - 1) → y ≤ x", true),
  ("∀ x y : Nat, ¬ x < y → y ≤ x", true),
  ("∀ x y : Int, x < y → x ≥ y → False", true),
  ("∀ n : Nat, n + 2 ≤ n + 1", false),
  ("∀ x y : Int, x + 2 ≤ y → 3*x + 6 < 3*y", false),
  ("∀ x y : Int, 3*x + 2*y ≤ 5 → -x + y ≤ 0 → y ≤ 0", false),
  ("∀ n : Int, 0 ≤ n", false),
  ("∀ x y : Nat, x - y + y = x", false)
]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  for (goal, solved) in tests do
    IO.eprintln goal
    let target ← elaborate env goal
    let (d, _, _) ← (underBinders target fun b => Linear.prove b).toIO coreContext {env}
    unless d.isSome == solved do throw <| IO.userError s!"unexpected result on {goal}"
    if let some d := d then
      let artifact ← exportTerm env `linearProof goal target d.proof #[`Init]
      IO.println s!"{goal} {artifact.term.length} characters, {d.metrics.rules} combinations"
