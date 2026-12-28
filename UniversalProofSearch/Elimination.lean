import Std

/-!
# Nonnegative integer combinations

A row represents `constant + Σ columns[i] * X[i] ≥ 0`. Each weight records
how often the corresponding input inequality occurs. Elimination crosses
every positive row with every negative row for the current column. A negative
constant row is a certificate of infeasibility. Variables follow the input
order, and all arithmetic here is exact.
-/

namespace UniversalProofSearch.Elimination

structure Row where
  constant : Int
  columns : Array Int
  weights : Array Nat
  deriving Inhabited, Repr

structure Stats where
  combinations : Nat := 0
  duplicates : Nat := 0
  peak : Nat := 0
  deriving Inhabited, Repr

def Row.cancels (r : Row) := r.columns.all (· == 0)

def Row.inconsistent (r : Row) := r.cancels && r.constant < 0

private def scaled (a b : Nat) (x y : Int) : Int := a * x + b * y

def Row.combine (x y : Row) (i : Nat) : Row :=
  let a := x.columns[i]!.natAbs
  let b := y.columns[i]!.natAbs
  let g := a.gcd b
  let u := b / g
  let v := a / g
  { constant := scaled u v x.constant y.constant
    columns := x.columns.zipWith (scaled u v) y.columns
    weights := x.weights.zipWith (fun p q => u*p + v*q) y.weights }

/-- Only the key is divided. Proof coefficients always refer to the original
unscaled rows. Opposite signs remain distinct inequalities. -/
def Row.key (r : Row) : Array Int :=
  let values := r.columns.push r.constant
  let g := values.foldl (fun n x => n.gcd x.natAbs) 0
  if g ≤ 1 then values else values.map fun x => x / (g : Int)

/-- The work bound limits this auxiliary calculus. It has no effect on the
certificate enumeration. A miss makes no claim about integer feasibility. -/
def refute (inputs : Array Row) (limit := 65536) : Option Row × Stats := Id.run do
  let some first := inputs[0]? | return (none,{})
  let mut stats : Stats := {peak := inputs.size}
  if let some bad := inputs.find? Row.inconsistent then return (some bad,stats)
  let mut rows := inputs
  for col in [:first.columns.size] do
    let mut positive := #[]
    let mut negative := #[]
    let mut next := #[]
    let mut seen : Std.HashSet (Array Int) := {}
    for r in rows do
      let coeff := r.columns[col]!
      if coeff > 0 then positive := positive.push r
      else if coeff < 0 then negative := negative.push r
      else if !r.cancels then
        next := next.push r
        seen := seen.insert r.key
    for p in positive do
      for n in negative do
        if stats.combinations ≥ limit then return (none,stats)
        stats := { stats with combinations := stats.combinations + 1 }
        let r := p.combine n col
        if r.inconsistent then return (some r,stats)
        if r.cancels then continue
        let key := r.key
        if seen.contains key then
          stats := { stats with duplicates := stats.duplicates + 1 }
        else
          next := next.push r
          seen := seen.insert key
    rows := next
    stats := { stats with peak := max stats.peak rows.size }
    if rows.isEmpty then break
  return (none,stats)

end UniversalProofSearch.Elimination
