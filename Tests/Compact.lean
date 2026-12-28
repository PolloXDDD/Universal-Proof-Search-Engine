import UniversalProofSearch.Compact.Coverage

open UniversalProofSearch Lean

#print axioms UniversalProofSearch.Compact.reachable
#print axioms UniversalProofSearch.Compact.eventual

def telescope : Nat → Expr
  | 0 => mkConst ``False
  | n+1 => .mdata {} (.forallE `h (mkConst ``True) (telescope n) .default)

/-- Use an alphabet and a resource bound larger than every symbol and
level possible in this comparison. All strings here are valid Unicode. -/
def main : IO Unit := do
  let symbols := Thunk.mk fun _ => Array.replicate 8192 `x
  let mut rows := #[]
  let mut checked := 0
  let mut total := 0
  for raw in Enumeration.layers 12 do
    let n := rows.size
    let row := Compact.makeRow rows n
    rows := rows.push row
    let mut decoded := #[]
    for i in [:raw.count] do
      let t := raw.atRank i
      if let some c := Certificate.decode t then
        unless c.encode == t do throw <| IO.userError s!"noncanonical raw tree at {n}/{i}"
        decoded := decoded.push c
    for d in [0,1,2,4,7] do
      let tgt := telescope d
      let block := Compact.finish row n (Certificate.arity tgt)
      let mut reference : Std.HashSet UniversalProofSearch.Tree := {}
      for c in decoded do
        if let .ok _ := c.interpret symbols 8192 0 (some tgt) then
          reference := reference.insert c.encode
      unless reference.size == block.count do
        throw <| IO.userError s!"count mismatch at size {n}, depth {d}"
      for i in [:block.count] do
        let c := block.atRank i
        unless c.encode.size == n && reference.contains c.encode do
          throw <| IO.userError s!"invalid or repeated dense rank {n}/{i} at depth {d}"
        reference := reference.erase c.encode
        checked := checked + 1
      unless reference.isEmpty do throw <| IO.userError "missing certificates"
    total := total + raw.count
  IO.println s!"Matched {checked} dense ranks against {total} raw trees at five binder depths."
