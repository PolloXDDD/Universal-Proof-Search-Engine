import Init

/-!
An independent set of inputs. This file contains definitions only, so no
library theorem about the functions below can be supplied to the prover.
-/
namespace Workshop

inductive Grove (α : Type) where
  | bud : α → Grove α
  | fork : Grove α → Grove α → Grove α

def turn {α : Type} : Grove α → Grove α
  | .bud a => .bud a
  | .fork l r => .fork (turn r) (turn l)

def buds {α : Type} : Grove α → Nat
  | .bud _ => 1
  | .fork l r => buds l + buds r

def tally {α : Type} (w : Nat) : Grove α → Nat
  | .bud _ => w
  | .fork l r => tally w l + tally w r

def steps : Nat → Nat
  | 0 => 2
  | n+1 => steps n + 3

def accumulate : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => accumulate n (a + 3)

end Workshop
