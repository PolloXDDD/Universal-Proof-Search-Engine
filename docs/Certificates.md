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
