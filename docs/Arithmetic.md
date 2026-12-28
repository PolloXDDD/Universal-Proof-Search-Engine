# Arithmetic certificates

## Reduction

For a closed proposition with a computational `Decidable` instance, the engine
can produce `of_decide_eq_true` with a reflexivity proof. The kernel must reduce
the decision to true. No native-evaluation axiom is admitted.

## Polynomial equality

The reifier interprets addition, multiplication and literal natural powers
over `Nat` and `Int`. Negation and subtraction are ring operations only over
`Int`. Over `Nat`, subtraction is an opaque indeterminate. Thus it cannot
prove the false equation `a - b + b = a` unconditionally. Repeated opaque
terms share a variable, so `f a + b + f a = b + 2 * f a` works for an
arbitrary natural-valued function.

Normal forms are sparse polynomials in the same ordered symbol table. The
engine uses Lean's `Init.Grind.Ring` reflection theorems directly. The
`eq_normS` certificate checks natural semiring equality. For integers, both
sides are related to a definitionally common polynomial by
`Expr.denote_toPolyX_k`. Those theorems are available from `import Init`.
The solver does not call the `grind` tactic.

The finite normalizer bounds distributed products and literal exponents at
4096. An out-of-budget expression is left to the other procedures. Formal
polynomial identity is sufficient for equality. It does not characterize
every identity involving arbitrary opaque operations.
