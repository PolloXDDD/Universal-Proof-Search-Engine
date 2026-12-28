import UniversalProofSearch.Kernel

/-!
# Static conditions for certificate interpretation

An expected type is available only at the root and under other implicit
introductions. Every other binder has an explicit domain. This file proves
that a successful interpretation obeys both the variable bounds and the
introduction bound used by the compact enumeration.
-/

namespace UniversalProofSearch.Certificate
open Lean Tree

def variableCost : Nat → Nat
  | 0 => 0
  | i + 1 => 3 + (number i).size

/-- Each constant overhead is the cost of its constructor tag and any
additional pairing nodes. The next theorem checks this against the codec. -/
def cost : Certificate → Nat
  | .var i => variableCost i
  | .intro b => 1 + b.cost
  | .app f x => 2 + (f.cost + x.cost)
  | .const s us => 5 + ((number s).size + (numbers us).size)
  | .sort u => 5 + (number u).size
  | .lam a b => 6 + (a.cost + b.cost)
  | .pi a b => 7 + (a.cost + b.cost)
  | .localDef a v b => 8 + (a.cost + (v.cost + b.cost))
  | .proj s i v => 9 + ((number s).size + ((number i).size + v.cost))
  | .natLit n => 6 + (number n).size
  | .strLit cs => 7 + (numbers cs).size

@[simp] theorem cost_eq (c : Certificate) : c.cost = c.encode.size := by
  induction c with
  | var i =>
    cases i with
    | zero => rfl
    | succ i => simp [cost, variableCost, encode, tag, Tree.size, Tree.number]; omega
  | _ => simp [cost, encode, tag, Tree.size, Tree.number, *] <;> omega

/-- Syntactically visible binders in the expected type. -/
def arity : Expr → Nat
  | .mdata _ e => arity e
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

@[simp] theorem arity_consume (e : Expr) : arity e.consumeMData = arity e := by
  induction e <;> simp [Expr.consumeMData, arity, *]

def available (e : Option Expr) := (e.map arity).getD 0

def Scoped (d cap : Nat) : Certificate → Prop
  | .var i => i < d
  | .intro b => 0 < cap ∧ b.Scoped (d + 1) (cap - 1)
  | .app f x => f.Scoped d 0 ∧ x.Scoped d 0
  | .lam a b | .pi a b => a.Scoped d 0 ∧ b.Scoped (d + 1) 0
  | .localDef a v b => a.Scoped d 0 ∧ v.Scoped d 0 ∧ b.Scoped (d + 1) 0
  | .proj _ _ v => v.Scoped d 0
  | _ => True

private theorem bound {α β ε : Type} {m : Except ε α} {f : α → Except ε β} {y : β}
    (h : m >>= f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem scoped_of_interpret {names : Thunk (Array Name)} {limit depth : Nat}
    {expected : Option Expr} {c : Certificate} {e : Expr}
    (h : c.interpret names limit depth expected = .ok e) :
    c.Scoped depth (available expected) := by
  induction c generalizing depth expected e with
  | var i =>
    rw [interpret] at h
    split at h
    · assumption
    · contradiction
  | app f x hf hx =>
    rw [interpret] at h
    obtain ⟨_,hu,rest⟩ := bound h
    obtain ⟨_,hv,_⟩ := bound rest
    exact ⟨hf hu,hx hv⟩
  | intro b ih =>
    rw [interpret] at h
    cases expected with
    | none => contradiction
    | some t =>
      simp only [Option.map_some] at h
      split at h
      next n a u bi he =>
        obtain ⟨_,hu,_⟩ := bound h
        have har : arity t = arity u + 1 := by
          rw [← arity_consume t, Option.some.inj he, arity]
        simp only [Scoped, available, Option.map_some, Option.getD_some, har, Nat.add_sub_cancel]
        exact ⟨Nat.zero_lt_succ _, ih hu⟩
      next => contradiction
  | lam a b ha hb | pi a b ha hb =>
    rw [interpret] at h
    obtain ⟨_,hu,rest⟩ := bound h
    obtain ⟨_,hv,_⟩ := bound rest
    exact ⟨ha hu,hb hv⟩
  | localDef a v b ha hv hb =>
    rw [interpret] at h
    obtain ⟨_,ht,rest⟩ := bound h
    obtain ⟨_,hu,rest⟩ := bound rest
    obtain ⟨_,hw,_⟩ := bound rest
    exact ⟨ha ht,hv hu,hb hw⟩
  | proj s i v ih =>
    rw [interpret] at h
    obtain ⟨_,_,rest⟩ := bound h
    obtain ⟨_,hu,_⟩ := bound rest
    exact ih hu
  | _ => trivial

def wrap : Nat → Certificate → Certificate
  | 0, b => b
  | n+1, b => .intro (wrap n b)

theorem cost_wrap (i : Nat) (b : Certificate) : (wrap i b).cost = i + b.cost := by
  induction i with
  | zero => simp only [wrap, Nat.zero_add]
  | succ i ih => rw [wrap, cost, ih]; omega

theorem peel {c : Certificate} {d cap : Nat} (h : c.Scoped d cap) :
    ∃ i ≤ cap, ∃ b, c = wrap i b ∧ b.Scoped (d + i) 0 := by
  induction c generalizing d cap with
  | intro b ih =>
    obtain ⟨pos,hb⟩ := h
    obtain ⟨i,hi,t,ht,sc⟩ := ih hb
    refine ⟨i+1, by omega, t, by rw [wrap, ht], ?_⟩
    rw [show d+(i+1) = d+1+i by omega]
    exact sc
  | _ => exact ⟨0, Nat.zero_le _, _, rfl, h⟩

end UniversalProofSearch.Certificate
