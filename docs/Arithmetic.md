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

## Exact elimination

Write a bound `L ≤ R` as a row whose polynomial is `R - L`. This subtraction
is on coefficient vectors over the integers, even for natural-valued inputs.
Strict comparisons become bounds by adding one to the left. An equality gives
two bounds. Each distinct monomial gets a column. Every natural-valued monomial
has a nonnegativity proof. Over the integers the solver supplies one for a
monomial whose exponents are all even, using a square.

For one column, combine every positive row with every negative row. Multiply
by the least positive integer factors that cancel that column. Keep a vector
of nonnegative multipliers over the input inequalities. Normalized keys remove
positive scalar duplicates without changing the stored multipliers. Columns
are processed in input order.

For example, assume these inequalities over the integers.

```text
3x + 2y ≤ 5
−x + y ≤ 0
```

Adding three copies of the second bound to the first gives `5y ≤ 5`. To
prove `y ≤ 1`, assume `2 ≤ y`. Five copies of this last bound give
`10 ≤ 5y`. Combining them eliminates both variables and yields a gap of
five. The standalone Lean artifact reconstructs the nonnegative sum, proves
the gap by polynomial reflection, then uses irreflexivity of strict order.

Only the final multipliers are replayed. The kernel need not trust the row
operations, hash table, duplicate elimination or the choice of columns.
This is a sufficient contradiction test. It is incomplete for integer
feasibility, especially when divisibility or a case split is essential.
The finite pass stops at 65,536 pair combinations per refutation.
