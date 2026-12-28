import UniversalProofSearch.Exact
import UniversalProofSearch.Replay

open Lean UniversalProofSearch

def goals : List (String × Bool) := [
  ("∃ n : Nat, n*n = 15241578750190521", true),
  ("∃ n : Nat, n*n = 51", false),
  ("∃ n : Int, n*n*n = -343", true),
  ("∃ n : Int, n*n = 25 ∧ n < 0", true),
  ("∃ b : Bool, (!b) = true", true),
  ("∀ n : Nat, ∃ m, m > n", true),
  ("∀ a b : Nat, ∃ k : Nat, 2*k+2 = a+a+b+b+10", true),
  ("∀ a : Int, ∃ k, k + 3 = 2 * a", true),
  ("∀ (α : Type) (xs : List α), ∃ y, xs = y", true),
  ("∃ ys : List Nat, ys.length = 1", true),
  ("∀ n : Nat, n ≤ n + 3 ∧ 0 < n + 1", true),
  ("∀ n : Nat, n + 1 ≠ n", true),
  ("∀ n : Nat, ∃ m, n < m ∧ m < n+2", true),
  ("∃ n : Nat, n % 7 = 5", true),
  ("∃ n : Nat, n*n = 144 ∧ ∃ x, x+n=15", true),
  ("∃ x : Nat × Bool, x.2 = true", true),
  ("∃ n : Nat, n < 0", false),
  ("∀ P : Nat → Prop, P 1000000 → ∃ n, P n", true),
  ("∀ P : Nat → Prop, P 1000000 → ∃ n, P n ∧ n > 8", true),
  ("∀ P : Prop, ∃ Q : Prop, Q ↔ (P → ¬P)", true),
  ("∀ a b : Nat, ∃ k : Nat, 2*k + 2 = a*a + a*a + 4*b + 10", true),
  ("∀ x : Nat, ∃ y : Nat, x+1 < y ∧ y ≤ x+2", true),
  ("∃ x : Int, x*x = -4", false),
  ("∀ a b : Nat, ∃ k : Nat, 2*k = 2*a+2*b+1", false)
]

def compareRoots : IO Unit := do
  for p in [1:12] do
    let mut lower := 0
    for n in [:2048] do
      if (lower+1)^p ≤ n then lower := lower + 1
      let expected := if lower^p == n then some lower else none
      unless Witness.root? n p == expected do
        throw <| IO.userError s!"root mismatch for n={n}, exponent={p}"

unsafe def main : IO Unit := do
  compareRoots
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  for (goal, solved) in goals do
    let target ← elaborate env goal
    let cfg : ExactConfig := { engine := .witness, numerals := 5 }
    let (d, _, _) ← (deduce target cfg).toIO coreContext {env}
    unless d.isSome == solved do throw <| IO.userError s!"unexpected result on {goal}"
    if let some d := d then
      let artifact ← exportTerm env `constructedWitness goal target d.proof #[`Init]
      IO.println s!"{goal} ({artifact.term.length} characters)"
      if goal.contains "15241578750190521" then
        unless d.metrics.applications == 1 && artifact.term.contains "123456789" do
          throw <| IO.userError "an exact square should require a single witness check"
      if goal.contains "% 7" then
        unless d.metrics.applications == 6 do
          throw <| IO.userError "constructor values and literals should share slots"
