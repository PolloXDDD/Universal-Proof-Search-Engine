import UniversalProofSearch.Compact.Scope

/-!
# Random access in the grammar of well-scoped certificates

Row n contains the blocks of cost n-d at every depth d up to n.
The sum of cost and depth decreases on every edge of an explicit term.
Consequently a single new row suffices to advance the schedule by one
size. The leading implicit introductions are handled as an outer sum.
-/

namespace UniversalProofSearch.Block
variable {α β γ : Type}

def transform (f : α → β) (b : Block α) : Block β :=
  ⟨b.count, fun i => f (b.atRank i)⟩

def cross (f : α → β → γ) (a : Block α) (b : Block β) : Block γ :=
  ⟨a.count * b.count, fun i => f (a.atRank (i / b.count)) (b.atRank (i % b.count))⟩

/-- A finite disjoint sum indexed by the half-open range from zero to n. -/
def choose [Inhabited α] (f : Nat → Block α) : Nat → Block α
  | 0 => default
  | k + 1 => (choose f k).sum (f k)

/-- Enumerate a product by the sum of the two component costs. -/
def convolution [Inhabited γ] (f : α → β → γ) (a : Nat → Block α) (b : Nat → Block β)
    (n : Nat) : Block γ :=
  choose (fun i => cross f (a i) (b (n-i))) (n+1)

/-- Pay a constructor's fixed cost before allocating the remaining budget. -/
def pay [Inhabited α] (cost total : Nat) (payload : Nat → Block α) : Block α :=
  if cost ≤ total then payload (total-cost) else default

theorem transformed {a : Block α} {x : α} (f : α → β) (h : a.Contains x) :
    (a.transform f).Contains (f x) := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,by simp [transform,e]⟩

theorem crossed {a : Block α} {b : Block β} {x : α} {y : β} (f : α → β → γ)
    (hx : a.Contains x) (hy : b.Contains y) : (cross f a b).Contains (f x y) := by
  obtain ⟨i, hi, ex⟩ := hx
  obtain ⟨j, hj, ey⟩ := hy
  have pos : 0 < b.count := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  refine ⟨j + b.count * i, ?_, ?_⟩
  · change _ < a.count * b.count
    calc
      _ < b.count + b.count * i := Nat.add_lt_add_right hj _
      _ = (i + 1) * b.count := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  · simp [cross, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, ex, ey]

theorem chosen [Inhabited α] {f : Nat → Block α} {x : α} {n : Nat}
    (i : Nat) (hi : i < n) (h : (f i).Contains x) : (choose f n).Contains x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [choose]
    by_cases he : i = n
    · subst i
      exact right h
    · exact left (ih (by omega))

theorem combined [Inhabited γ] {a : Nat → Block α} {b : Nat → Block β}
    {i j : Nat} {x : α} {y : β} (f : α → β → γ)
    (hx : (a i).Contains x) (hy : (b j).Contains y) :
    (convolution f a b (i+j)).Contains (f x y) := by
  apply chosen i (by omega)
  rw [Nat.add_sub_cancel_left]
  exact crossed f hx hy

@[simp] theorem paid [Inhabited α] (k i : Nat) (f : Nat → Block α) :
    pay k (k+i) f = f i := by
  simp [pay]

end UniversalProofSearch.Block

namespace UniversalProofSearch.Compact
open Block Certificate Tree

structure Row where
  digits : Block Nat
  lists : Block (List Nat)
  terms : Array (Block Certificate)
  deriving Inhabited

abbrev Table := Array Row

def digit (t : Table) (s : Nat) := t[s]!.digits
def vector (t : Table) (s : Nat) := t[s]!.lists
def plain (t : Table) (d s : Nat) := t[s+d]!.terms[d]!

def makeDigit (t : Table) (s : Nat) : Block Nat :=
  if s == 0 then single 0
  else
    let one := (digit t (s-1)).transform (fun k => 2*k+1)
    let two := pay 2 s fun n => (digit t n).transform (fun k => 2*k+2)
    one.sum two

def makeVector (t : Table) (s : Nat) : Block (List Nat) :=
  if s == 0 then single []
  else convolution List.cons (digit t) (vector t) (s-1)

def production (t : Table) (d s : Nat) : Nat → Block Certificate
  | 0 => choose (fun i => if variableCost i == s then single (.var i) else default) d
  | 1 => pay 2 s (convolution .app (plain t d) (plain t d))
  | 2 => pay 5 s (convolution .const (digit t) (vector t))
  | 3 => pay 5 s fun n => (digit t n).transform .sort
  | 4 => pay 6 s (convolution .lam (plain t d) (plain t (d+1)))
  | 5 => pay 7 s (convolution .pi (plain t d) (plain t (d+1)))
  | 6 => pay 8 s (convolution (fun a p => .localDef a p.1 p.2) (plain t d)
      (convolution Prod.mk (plain t d) (plain t (d+1))))
  | 7 => pay 9 s (convolution (fun k p => .proj k p.1 p.2) (digit t)
      (convolution Prod.mk (digit t) (plain t d)))
  | 8 => pay 6 s fun n => (digit t n).transform .natLit
  | 9 => pay 7 s fun n => (vector t n).transform .strLit
  | _ => default

def makeRow (t : Table) (n : Nat) : Row :=
  { digits := makeDigit t n, lists := makeVector t n
    terms := Array.ofFn fun d : Fin (n+1) => choose (production t d.val (n-d.val)) 10 }

def rows : Nat → Table
  | 0 => #[]
  | n+1 =>
    let t := rows n
    t.push (makeRow t n)

def finish (r : Row) (n cap : Nat) : Block Certificate :=
  choose (fun i => r.terms[i]!.transform (wrap i)) (min n cap + 1)

/-- A dense address space. Decoding one rank follows the stored cardinalities
and allocates only the selected certificate. -/
def layer (n cap : Nat) : Block Certificate :=
  finish (makeRow (rows n) n) n cap

end UniversalProofSearch.Compact
