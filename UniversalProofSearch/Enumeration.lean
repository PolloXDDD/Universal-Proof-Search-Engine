import Std

/-!
# A random-access, graded enumeration of finite ordered binary trees

A block contains a cardinality and a function that addresses one element.
Sums split an interval. Products split a rank into a quotient and a remainder.
Only the interval descriptors are allocated. No list of prior trees is retained.
-/

namespace UniversalProofSearch

inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node a b => a.size + b.size + 1

structure Block (α : Type) where
  count : Nat
  atRank : Nat → α

namespace Block

variable {α : Type}

instance [Inhabited α] : Inhabited (Block α) := ⟨⟨0, fun _ => default⟩⟩

def Contains (b : Block α) (x : α) : Prop :=
  ∃ i, i < b.count ∧ b.atRank i = x

def single (x : α) : Block α := ⟨1, fun _ => x⟩

def sum (a b : Block α) : Block α :=
  ⟨a.count + b.count, fun i =>
    if i < a.count then a.atRank i else b.atRank (i - a.count)⟩

def product (a b : Block Tree) : Block Tree :=
  ⟨a.count * b.count, fun i => .node (a.atRank (i / b.count)) (b.atRank (i % b.count))⟩

theorem left {a b : Block α} {x : α} (h : a.Contains x) : (sum a b).Contains x := by
  obtain ⟨i, hi, hx⟩ := h
  exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right ..), by simp [sum, hi, hx]⟩

theorem right {a b : Block α} {x : α} (h : b.Contains x) : (sum a b).Contains x := by
  obtain ⟨i, hi, hx⟩ := h
  exact ⟨a.count + i, Nat.add_lt_add_left hi _, by simp [sum, hx, Nat.not_lt_of_ge (Nat.le_add_right a.count i)]⟩

theorem both {a b : Block Tree} {x y : Tree} (hx : a.Contains x) (hy : b.Contains y) :
    (product a b).Contains (.node x y) := by
  obtain ⟨i, hi, ex⟩ := hx
  obtain ⟨j, hj, ey⟩ := hy
  have pos : 0 < b.count := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  refine ⟨j + b.count * i, ?_, ?_⟩
  · change _ < a.count * b.count
    calc
      _ < b.count + b.count * i := Nat.add_lt_add_right hj _
      _ = (i + 1) * b.count := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  · simp [product, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, ex, ey]

end Block

namespace Enumeration

/-- The first k root splits for a tree with n + 1 internal nodes. -/
def splits (prev : Array (Block Tree)) (n : Nat) : Nat → Block Tree
  | 0 => default
  | k + 1 => (splits prev n k).sum (prev[k]!.product prev[n - k]!)

/-- Layers 0 through n. All products refer to already constructed layers. -/
def layers : Nat → Array (Block Tree)
  | 0 => #[Block.single .leaf]
  | n + 1 =>
    let prev := layers n
    prev.push (splits prev n (n + 1))

def layer (n : Nat) : Block Tree := (layers n)[n]!

@[simp] theorem length (n : Nat) : (layers n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layers, ih]

theorem earlier (n i : Nat) (h : i ≤ n) : (layers n)[i]! = layer i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hi : i ≤ n
    · have lt : i < (layers n).size := by simp; omega
      rw [layers, getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt lt]
      rw [← ih hi, getElem!_pos (layers n) i lt]
    · have : i = n + 1 := by omega
      subst i
      rfl

theorem last (n : Nat) : layer (n + 1) = splits (layers n) n (n + 1) := by
  simp [layer, layers, getElem!_pos, Array.getElem_push]

private theorem inSplits {prev : Array (Block Tree)} {x y : Tree} {n i k : Nat}
    (hi : i < k) (hx : prev[i]!.Contains x) (hy : prev[n - i]!.Contains y) :
    (splits prev n k).Contains (.node x y) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [splits]
    by_cases h : i = k
    · subst i
      exact Block.right (Block.both hx hy)
    · exact Block.left (ih (by omega))

/-- Every finite certificate occurs at a finite address in its exact size layer. -/
theorem coverage (t : Tree) : (layer t.size).Contains t := by
  induction t with
  | leaf => exact ⟨0, by decide, rfl⟩
  | node x y hx hy =>
    rw [Tree.size, last]
    apply inSplits (i := x.size) (by omega)
    · rw [earlier _ _ (by omega)]
      exact hx
    · rw [Nat.add_sub_cancel_left, earlier _ _ (by omega)]
      exact hy

/-- A stage visits every size up to and including its index. The checker allowance grows
with the stage. This formulation also covers checkers that can time out on small inputs. -/
def Visits (stage allowance : Nat) (t : Tree) : Prop :=
  ∃ n, n ≤ stage ∧ allowance ≤ stage + 1 ∧ (layer n).Contains t

theorem fair (t : Tree) (allowance : Nat) :
    ∃ first, ∀ stage ≥ first, Visits stage allowance t := by
  exact ⟨max t.size allowance, fun stage h => ⟨t.size, by omega, by omega, coverage t⟩⟩

/-- Parallel workers partition a layer by residues. -/
theorem worker (i jobs : Nat) (h : 0 < jobs) :
    ∃ r q, r < jobs ∧ i = r + jobs * q := by
  exact ⟨i % jobs, i / jobs, Nat.mod_lt _ h, (Nat.mod_add_div _ _).symm⟩

end Enumeration
end UniversalProofSearch
