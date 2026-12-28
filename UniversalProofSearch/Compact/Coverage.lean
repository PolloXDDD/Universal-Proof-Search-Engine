import UniversalProofSearch.Compact.Grammar

/-!
# Coverage of the dense schedule

Theorems in this file refer to the same row constructors and random-access
blocks as the executable. They do not assume that the decoder is surjective
on raw trees or that any complete layer fits in machine memory.
-/

namespace UniversalProofSearch.Compact
open Block Certificate Tree

@[simp] theorem rowCount (n : Nat) : (rows n).size = n := by
  induction n <;> simp [rows, *]

theorem earlier (n i : Nat) (hi : i < n) : (rows n)[i]! = makeRow (rows i) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lt : i < n
    · have hi' : i < (rows n).size := by simp [lt]
      rw [rows, getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt hi']
      rw [← ih lt, getElem!_pos (rows n) i hi']
    · have : i = n := by omega
      subst i
      simp [rows, getElem!_pos, Array.getElem_push]

private theorem singleton {α : Type} (x : α) : (single x).Contains x :=
  ⟨0,Nat.zero_lt_succ _,rfl⟩

private theorem digitOf (x : Nat) : (makeDigit (rows (number x).size) (number x).size).Contains x := by
  induction x using Tree.number.induct with
  | case1 => rw [number, Tree.size]; exact singleton 0
  | case2 n ih =>
    rw [number]
    split
    next even =>
      simp only [Tree.size, Nat.zero_add, makeDigit, beq_iff_eq, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      apply left
      rw [digit, earlier _ _ (by omega)]
      have e : n.succ = 2 * (n/2) + 1 := by omega
      exact e.symm ▸ transformed (fun k => 2*k+1) ih
    next odd =>
      simp only [Tree.size, Nat.zero_add, makeDigit, beq_iff_eq, Nat.succ_ne_zero, ite_false]
      apply right
      rw [show 1 + (number (n/2)).size + 1 = 2 + (number (n/2)).size by omega, paid,
        digit, earlier _ _ (by omega)]
      have e : n.succ = 2 * (n/2) + 2 := by omega
      exact e.symm ▸ transformed (fun k => 2*k+2) ih

private theorem digitsEarlier {n x : Nat} (h : (number x).size < n) :
    (digit (rows n) (number x).size).Contains x := by
  rw [digit, earlier _ _ h]
  exact digitOf x

private theorem vectorOf (xs : List Nat) :
    (makeVector (rows (numbers xs).size) (numbers xs).size).Contains xs := by
  induction xs with
  | nil => exact singleton _
  | cons x xs ih =>
    simp only [numbers, Tree.size, makeVector, beq_iff_eq, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel]
    apply combined
    · exact digitsEarlier (by omega)
    · rw [vector, earlier _ _ (by omega)]
      exact ih

private theorem vectorsEarlier {n : Nat} {xs : List Nat} (h : (numbers xs).size < n) :
    (vector (rows n) (numbers xs).size).Contains xs := by
  rw [vector, earlier _ _ h]
  exact vectorOf xs

private theorem entry (t : Table) (s d : Nat) :
    (makeRow t (s+d)).terms[d]! = choose (production t d s) 10 := by
  rw [getElem!_pos (makeRow t (s+d)).terms d (by simp [makeRow]; omega)]
  simp [makeRow]

private def Present (d : Nat) (c : Certificate) :=
  (choose (production (rows (c.cost + d)) d c.cost) 10).Contains c

private theorem subterm {n d : Nat} {c : Certificate}
    (ih : Present d c) (h : c.cost + d < n) : (plain (rows n) d c.cost).Contains c := by
  rw [plain, earlier _ _ h, entry]
  exact ih

private theorem plainOf (c : Certificate) (d : Nat) (sc : c.Scoped d 0) : Present d c := by
  unfold Present
  induction c generalizing d with
  | var i =>
    apply chosen 0 (by decide)
    rw [production, cost]
    apply chosen i sc
    simp only [beq_self_eq_true, ite_true]
    exact singleton _
  | intro b ih => exact False.elim (Nat.not_lt_zero _ sc.1)
  | app f x hf hx =>
    apply chosen 1 (by decide)
    rw [production, cost, paid]
    apply combined
    · exact subterm (hf d sc.1) (by omega)
    · exact subterm (hx d sc.2) (by omega)
  | const s us =>
    apply chosen 2 (by decide)
    rw [production, cost, paid]
    apply combined
    · exact digitsEarlier (by omega)
    · exact vectorsEarlier (by omega)
  | sort u =>
    apply chosen 3 (by decide)
    rw [production, cost, paid]
    exact transformed _ (digitsEarlier (by omega))
  | lam a b ha hb =>
    apply chosen 4 (by decide)
    rw [production, cost, paid]
    apply combined
    · exact subterm (ha d sc.1) (by omega)
    · exact subterm (hb (d+1) sc.2) (by omega)
  | pi a b ha hb =>
    apply chosen 5 (by decide)
    rw [production, cost, paid]
    apply combined
    · exact subterm (ha d sc.1) (by omega)
    · exact subterm (hb (d+1) sc.2) (by omega)
  | localDef a v b ha hv hb =>
    apply chosen 6 (by decide)
    rw [production, cost, paid]
    apply combined (x := a) (y := (v,b))
    · exact subterm (ha d sc.1) (by omega)
    · apply combined
      · exact subterm (hv d sc.2.1) (by omega)
      · exact subterm (hb (d+1) sc.2.2) (by omega)
  | proj s i v hv =>
    apply chosen 7 (by decide)
    rw [production, cost, paid]
    apply combined (x := s) (y := (i,v))
    · exact digitsEarlier (by omega)
    · apply combined
      · exact digitsEarlier (by omega)
      · exact subterm (hv d sc) (by omega)
  | natLit u =>
    apply chosen 8 (by decide)
    rw [production, cost, paid]
    exact transformed _ (digitsEarlier (by omega))
  | strLit cs =>
    apply chosen 9 (by decide)
    rw [production, cost, paid]
    exact transformed _ (vectorsEarlier (by omega))

/-- All statically admissible certificates have a dense address at exactly
the size used by the original tree schedule. -/
theorem coverage {c : Certificate} {cap : Nat} (h : c.Scoped 0 cap) :
    (layer c.encode.size cap).Contains c := by
  obtain ⟨i,hi,b,rfl,sc⟩ := peel h
  rw [Nat.zero_add] at sc
  rw [← cost_eq, cost_wrap, Nat.add_comm i]
  apply chosen i (by omega)
  rw [entry]
  exact transformed (wrap i) (plainOf b i sc)

/-- In particular, omitting malformed trees and out-of-scope terms
cannot omit a single successful interpretation. -/
theorem reachable {names : Thunk (Array Lean.Name)} {limit : Nat} {target e : Lean.Expr}
    {c : Certificate} (ok : c.interpret names limit 0 (some target) = .ok e) :
    (layer c.encode.size (arity target)).Contains c :=
  coverage (scoped_of_interpret ok)

theorem eventual {names : Thunk (Array Lean.Name)} {limit : Nat} {target e : Lean.Expr}
    {c : Certificate} (ok : c.interpret names limit 0 (some target) = .ok e)
    (accepts : Certificate → Nat → Prop)
    (stable : ∃ bound, ∀ budget ≥ bound, accepts c budget) :
    ∃ first, ∀ stage ≥ first, ∃ n i, n ≤ stage ∧ i < (layer n (arity target)).count ∧
      (layer n (arity target)).atRank i = c ∧ accepts c (stage+1) := by
  obtain ⟨i,hi,eq⟩ := reachable ok
  obtain ⟨bound,hb⟩ := stable
  exact ⟨max c.encode.size bound, fun stage hs =>
    ⟨c.encode.size, i, by omega, hi, eq, hb _ (by omega)⟩⟩

end UniversalProofSearch.Compact
