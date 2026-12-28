import UniversalProofSearch.Enumeration

open UniversalProofSearch Enumeration

def main : IO Unit := do
  let catalan := #[1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796, 58786]
  let table := layers (catalan.size - 1)
  let mut total := 0
  for n in [:catalan.size] do
    let block := table[n]!
    unless block.count == catalan[n]! do
      throw <| IO.userError s!"wrong layer cardinality at {n}"
    let mut seen : Std.HashSet Tree := {}
    for r in [:3] do
      let mut i := r
      while i < block.count do
        let t := block.atRank i
        unless t.size == n && !seen.contains t do
          throw <| IO.userError s!"invalid or duplicate rank at {n}, {i}"
        seen := seen.insert t
        i := i + 3
    unless seen.size == block.count do throw <| IO.userError "lost rank"
    total := total + seen.size
  IO.println s!"Checked {total} distinct trees across {catalan.size} layers."
