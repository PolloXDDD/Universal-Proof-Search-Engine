import UniversalProofSearch.Enumeration

/-!
# The certificate language

A certificate describes a monomorphic kernel expression in de Bruijn notation.
Symbols index the fixed environment, including its local lemma extension.
`intro` is a short encoding of a lambda whose domain is visible in the goal.
The general lambda constructor remains available in every position.
-/

namespace UniversalProofSearch

namespace Tree

/-- Bijective binary digits. The empty word represents zero. -/
def number : Nat → Tree
  | 0 => .leaf
  | n + 1 => .node (if n % 2 = 0 then .leaf else .node .leaf .leaf) (number (n / 2))
termination_by n => n
decreasing_by omega

def asNumber : Tree → Option Nat
  | .leaf => some 0
  | .node .leaf rest => (asNumber rest).map (fun n => 2 * n + 1)
  | .node (.node .leaf .leaf) rest => (asNumber rest).map (fun n => 2 * n + 2)
  | _ => none

@[simp] theorem asNumber_number (n : Nat) : asNumber (number n) = some n := by
  induction n using number.induct with
  | case1 => rw [number, asNumber]
  | case2 n ih =>
    rw [number]
    split <;> simp [asNumber, ih] <;> omega

def numbers : List Nat → Tree
  | [] => .leaf
  | x :: xs => .node (number x) (numbers xs)

def asNumbers : Tree → Option (List Nat)
  | .leaf => some []
  | .node t ts => List.cons <$> t.asNumber <*> ts.asNumbers

@[simp] theorem asNumbers_numbers (xs : List Nat) : asNumbers (numbers xs) = some xs := by
  induction xs <;> simp [numbers, asNumbers, *] <;> rfl

end Tree

inductive Certificate where
  | var (index : Nat)
  | app (fn arg : Certificate)
  | intro (body : Certificate)
  | lam (domain body : Certificate)
  | pi (domain body : Certificate)
  | localDef (type value body : Certificate)
  | sort (level : Nat)
  | const (symbol : Nat) (levels : List Nat)
  | proj (symbol field : Nat) (value : Certificate)
  | natLit (n : Nat)
  | strLit (chars : List Nat)
  deriving BEq, Repr, Inhabited

namespace Certificate

open Tree

private def tag (n : Nat) (payload : Tree) :=
  node (node (node leaf leaf) (number n)) payload

def encode : Certificate → Tree
  | .var 0 => leaf
  | .var (n + 1) => tag 0 (number n)
  | .intro b => node leaf b.encode
  | .app f x => node (node leaf f.encode) x.encode
  | .const s us => tag 1 (node (number s) (numbers us))
  | .sort u => tag 2 (number u)
  | .lam t b => tag 3 (node t.encode b.encode)
  | .pi t b => tag 4 (node t.encode b.encode)
  | .localDef t v b => tag 5 (node t.encode (node v.encode b.encode))
  | .proj s i v => tag 6 (node (number s) (node (number i) v.encode))
  | .natLit n => tag 7 (number n)
  | .strLit cs => tag 8 (numbers cs)

/-- Ill-shaped trees have no meaning. The decoder never elaborates source code. -/
def decode : Tree → Option Certificate
  | .leaf => some (.var 0)
  | .node .leaf b => intro <$> decode b
  | .node (.node .leaf f) x => app <$> decode f <*> decode x
  | .node (.node (.node .leaf .leaf) k) p =>
    match k.asNumber, p with
    | some 0, n => (fun i => var (i + 1)) <$> n.asNumber
    | some 1, .node s us => const <$> s.asNumber <*> us.asNumbers
    | some 2, u => sort <$> u.asNumber
    | some 3, .node t b => lam <$> decode t <*> decode b
    | some 4, .node t b => pi <$> decode t <*> decode b
    | some 5, .node t (.node v b) => localDef <$> decode t <*> decode v <*> decode b
    | some 6, .node s (.node i v) => proj <$> s.asNumber <*> i.asNumber <*> decode v
    | some 7, n => natLit <$> n.asNumber
    | some 8, cs => strLit <$> cs.asNumbers
    | _, _ => none
  | _ => none

@[simp] theorem roundtrip (c : Certificate) : decode c.encode = some c := by
  induction c with
  | var n => cases n <;> simp [encode, tag, decode]
  | _ => simp [encode, tag, decode, *] <;> rfl

/-- The size/rank traversal includes every constructor of the certificate grammar. -/
theorem reachable (c : Certificate) :
    ∃ n i, i < (Enumeration.layer n).count ∧
      decode ((Enumeration.layer n).atRank i) = some c := by
  obtain ⟨i, hi, heq⟩ := Enumeration.coverage c.encode
  exact ⟨c.encode.size, i, hi, by rw [heq, roundtrip]⟩

/-- An abstract bounded checker suffices. Each particular certificate only has
to succeed beyond some finite allowance. -/
theorem eventual (accepts : Certificate → Nat → Prop) (c : Certificate)
    (stable : ∃ bound, ∀ budget ≥ bound, accepts c budget) :
    ∃ first, ∀ stage ≥ first, ∃ n i, n ≤ stage ∧ i < (Enumeration.layer n).count ∧
      decode ((Enumeration.layer n).atRank i) = some c ∧ accepts c (stage + 1) := by
  obtain ⟨n, i, hi, hd⟩ := reachable c
  obtain ⟨bound, hb⟩ := stable
  exact ⟨max n bound, fun stage h => ⟨n, i, by omega, hi, hd, hb _ (by omega)⟩⟩

end Certificate
end UniversalProofSearch
