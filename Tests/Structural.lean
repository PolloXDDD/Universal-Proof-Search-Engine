import UniversalProofSearch.Exact
import UniversalProofSearch.Replay
import Tests.Fixtures

open Lean UniversalProofSearch

def tests : List (String × Engine × Bool) := [
  ("∀ (α β : Type) (f g : α → β), (∀ x, f x = g x) → f = g", .rewrite, true),
  ("∀ (α : Type) (f g : α → α) (x : α), (∀ y, f y = g y) → f (f x) = g (g x)", .rewrite, true),
  ("∀ n : Nat, 0 + n = n", .induction, true),
  ("∀ b : Bool, (!(!b)) = b", .induction, true),
  ("∀ (α : Type) (xs : List α), xs ++ [] = xs", .induction, true),
  ("∀ (α : Type) (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)", .induction, true),
  ("∀ (α : Type) (xs ys : List α), (xs ++ ys).length = xs.length + ys.length", .induction, true),
  ("∀ (α β : Type) (f : α → β) (xs : List α), (List.map f xs).length = xs.length", .induction, true),
  ("∀ (α β : Type) (f : α → β) (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f", .induction, true),
  ("∀ (α β γ : Type) (f : α → β) (g : β → γ) (xs : List α), (xs.map f).map g = xs.map (g ∘ f)", .induction, true),
  ("∀ (α : Type) (P Q : α → Prop), (∃ x, P x) → (∀ x, P x → Q x) → ∃ y, Q y", .induction, true),
  ("∀ (α : Type) (t : Workshop.Grove α), Workshop.turn (Workshop.turn t) = t", .induction, true),
  ("∀ (α : Type) (t : Workshop.Grove α), Workshop.buds (Workshop.turn t) = Workshop.buds t", .induction, true),
  ("∀ (α : Type) (w : Nat) (t : Workshop.Grove α), Workshop.tally w t = w * Workshop.buds t", .induction, true),
  ("∀ n, Workshop.steps n = 3*n+2", .induction, true),
  ("∀ n a, Workshop.accumulate n a = a + 3*n", .induction, true),
  ("∀ (α : Type) (xs ys : List α), xs ++ ys = ys ++ xs", .induction, false),
  ("∀ n, Workshop.steps n = 3*n+1", .induction, false),
  ("∀ (α : Type) (f g : α → α), f = g", .rewrite, false)
]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Tests.Fixtures }] {} (loadExts := true)
  let mut failed := 0
  for (goal, engine, solved) in tests do
    try
      let target ← elaborate env goal
      let (d, _, _) ← (deduce target {engine}).toIO coreContext {env}
      unless d.isSome == solved do throw <| IO.userError "unexpected result"
      if let some d := d then
        let artifact ← exportTerm env `structuralProof goal target d.proof #[`Tests.Fixtures]
        IO.println s!"{goal} ({d.method}, {artifact.term.length} characters)"
    catch e =>
      IO.eprintln s!"{goal}\n{e}"
      failed := failed + 1
  unless failed == 0 do throw <| IO.userError s!"{failed} structural checks failed"
