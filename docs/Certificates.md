# Certificate coverage

Fix a Lean environment, a closed proposition with numeric universe levels, and
the declaration names in module order, followed by local declarations. A certificate is
an element of [the inductive grammar](../UniversalProofSearch/Certificate.lean).
Its atoms are de Bruijn indices, sorts, constants with universe instantiations,
and natural or string literals. It can use applications, explicit lambda and
Pi binders, local definitions, and structure projections. An extra `intro`
constructor takes the domain from a syntactically visible Pi. Explicit
binders work even if the expected type is unavailable. Binder names and
elaborator metadata are unnecessary.

The interpretation yields a Lean expression or a failure. A successful
certificate for the target must yield a closed term accepted as the value
of a fresh kernel theorem of exactly that type. We also require all transitive
axiom dependencies to be in the set `propext`, `Classical.choice`,
`Quot.sound`. This excludes admissions and native evaluation axioms.
It is a statement about certificates in a fixed environment, not about
every extension of that environment or all possible Lean source files.

## Machine-checked part

* `Certificate.roundtrip` proves that decoding an encoded certificate returns
  that certificate. The numeric encoding uses bijective binary digits.
* `Enumeration.coverage` constructs a rank for any tree in its size layer.
  A layer is a sum over all root splits. Each split is a product of previous
  layers. The entries share their children via closures.
* `Certificate.reachable` composes those two theorems.
* `Certificate.eventual` handles any checker that eventually accepts a
  particular certificate at all sufficiently large budgets. Past a finite
  stage there is a scheduled accepting address at every stage.
* `Enumeration.worker` proves that striping by a positive worker count
  assigns every address to a worker.

To inspect the assumptions, run `#print axioms` on these names in the
`UniversalProofSearch` namespace. Run `lake env lean --run Tests/Kernel.lean`
to see a certificate accepted, a mismatched target rejected and an admitted
term caught by the audit.

## Scope of the guarantee

The mathematical schedule has no global cutoff. An implementation with fixed
time, memory, layer or term limits can return `unknown`. A fair traversal
requires each finite step to finish and sufficient resources for the target
certificate. Kernel execution, the runtime, input elaboration, and rendering
are outside the abstract coverage proof. An interruption or a resource
failure is never a proof of impossibility.

## A dense traversal of exactly the same sizes

The [compact grammar](../UniversalProofSearch/Compact/Grammar.lean) can skip
entire families of malformed codes before constructing a single tree.
It uses one row per sum of term cost and binder depth. Row `n` stores
the blocks

```text
  depth d = 0, ..., n
  cost  s = n - d
```

Every explicit subterm has a strictly smaller sum. For example, a lambda
pays six nodes before its two children split the remaining cost. Its body
gains one binder. The row of the body is still earlier than the parent row.
Thus a new layer needs only one additional row. Each block stores a count
and an unranking function. An application splits its budget in every
possible way between the function and its argument, taking the Cartesian
product at each split. The same construction indexes levels and vectors of
levels. A variable block contains precisely those indices below the current
depth with the designated cost.

Only the outer spine can contain `intro`. At cost `n` with `k` available
target binders, sum the blocks for depths zero through `min n k`, prefixing
each selected term by that many introductions. The implementation counts
binders in the actual expected expression, including through metadata.

* [Certificate.cost_eq and Certificate.scoped_of_interpret](../UniversalProofSearch/Compact/Scope.lean)
  establish equality with the original tree size and necessity of the scope
  conditions, respectively.
* [Compact.coverage](../UniversalProofSearch/Compact/Coverage.lean) shows that
  every certificate meeting the scope conditions occurs in its dense block.
  `Compact.reachable` therefore covers **every successful interpretation**.
  `Compact.eventual` composes this result with eventual acceptance.
* [The differential test](../Tests/Compact.lean) independently decodes all
  290,512 raw trees through size 12. It compares sets at five different
  binder depths, checking sizes, duplicates, omissions and exact counts.

The ordinal within a layer depends on the schedule. Cost and the encoded
tree do not. Scope is only a necessary condition. A dense rank can still
refer to a missing declaration, an ill-typed expression, an unsafe dependency
or a theorem of the wrong type.
