# Exact deduction

## Compiling a local strategy

For a sequent with hypotheses `P`, `P → Q`, `Q → R`, `Q → S`, and
`R → S → T`, compile each function to a subscription on its domain.
The arrival of a term of type `P` fills the slot for `Q`, waking both
subscriptions that require it. The last rule is curried. Its first firing
creates a subscription on `S`, and its second firing derives `T`.
A subscription also consumes arguments already present when it arrives.
The strategy is generated from the input types without a list of tactic
sequences to rank.

The engine also emits introduction rules for logical subformulas and
projection rules for new compound facts. For example, a request for
`∃ x, P x` compiles `Exists.intro` for precisely this type and predicate.
Applying it to a witness `a` creates a branch waiting for `P a`. There is
no requirement for a previously stated theorem about this goal.

## What can share a slot

Lean has definitional proof irrelevance. Once the first proof of a proposition
has arrived, later proofs of that same proposition cannot enable a distinct
well-typed elimination at the level of kernel equality. The index uses Lean
expression keys and equality after a small amount of definitional reduction.
Hash collisions do not justify equivalence.

Data have separate slots by value. For `x y : α`, a proof of `P y` can
supply a witness where `x` cannot. Merging all terms at type `α` would lose
that solution.

The application graph can have cycles. Applications of ordinary implications
saturate the current stratum. A dependent application or an application to
data advances one stratum. `--height N` bounds this generative part. This
finite subsystem does not claim completeness for Lean. Its deductions are
additional to the independent tree traversal.

## Reusing proved lemmas

A topological pass counts incoming edges once per distinct parent. A compound
proof needed by several parents is named by a local `let` in the emitted
certificate. For the example above, the proof of `Q` is emitted once.
No lemma added during one request silently becomes an axiom in another.

## Propositional equivalence and proof reconstruction

The decision diagram engine assigns variables by first occurrence. Reduced
ordered binary decision diagrams intern each triple of variable, high child
and low child. Equal children eliminate a test. An Apply table stores a Lean
equality proof with each operation on two node IDs. For example, it can
recognize both orders of a conjunction as one Boolean function. These
conversions use classical reasoning and propositional extensionality.
Non-logical expressions act as independent atoms. A non-true root says
nothing conclusive about the original typed problem.

A direct equality proof can be much larger than the diagram. In the default
mode, a true root also enables a second certificate compiler. It builds a
constructive sequent proof using invertible rules and the contraction-free
implication cases. If needed it proves absurdity under the negated goal and
uses classical double negation elimination. This last step uses the
propositional form of Glivenko's theorem as motivation. Every generated term
is checked. The engine makes no such completeness claim for predicate logic.

The sequent compiler assigns a symbolic proof variable to each formula.
When a rule succeeds it takes the free proof variables of the result as a
bit mask. A later obligation with the same conclusion and a superset of that
mask can reuse the open term by substitution. Failures are local to an exact
context. Beta reduction removes temporary applications introduced by the
implication rules. This gives a short alternative to serializing the whole
sequence of diagram conversions.

Select `--engine sequent` for constructive reconstruction alone or
`--engine bdd` for the direct diagram certificate. In batch measurements,
compare both the search time and the time spent replaying the exported proof.

## Ground congruence

The equality engine interns subterms in goals and hypotheses. Its disjoint
sets store an equality proof on every parent edge. Path compression composes
the proofs. Union by size retires one class and enqueues its parent
applications for reindexing. The signature of `f x` is the pair of current
representatives for `f` and `x`. A signature collision is explained by
congruence, with equalities for the function and the argument.

The direction matters. From `a = b` one may conclude `f a = f b`.
The converse needs injectivity. The engine can also move a proof of
`P a` across `a = b` or close a conflict with a disequality. For dependent
functions it only applies function equality at the same argument. General
dependent transport is outside this procedure.

## Rewriting and induction

The rewriting pass forms a graph of propositions. An edge is the equality
proof from applying a hypothesis in one of its two directions. The pass uses
Lean's rewrite primitive, including its first-match occurrence semantics.
It discards steps that leave unsolved metavariables. Each reachable expression
is visited once in breadth-first order up to `--height`. A successful path
transports a proof of the last vertex back to the initial one. A separate
function extensionality rule reduces an equality to pointwise equality.

The induction pass enumerates the local data in binder order. For an
inductive type it instantiates the recursor with a motive from the goal.
One schema fixes the remaining arguments. The other abstracts the later
binders into the motive. Existential elimination is also available. Each
minor premise is checked in its own context with the induction hypotheses
supplied by Lean. The pass rolls back metavariable assignments after each
attempt. These finite schemas cover one induction per path.

The [fixture module](../Tests/Fixtures.lean) defines a branching type, several
tree functions and two recurrences. It supplies no facts about them.
The accumulator case requires generalization because the recursive call
changes the second argument. Try it in a fresh build.

```sh
lake build upse Tests.Fixtures
lake env .lake/build/bin/upse --import Tests.Fixtures --engine induction \
  '∀ n a, Workshop.accumulate n a = a + 3*n'
lake env lean --run Tests/Structural.lean
```

The [resulting theorem](../examples/Accumulator.lean) imports only the
definitions and Lean's initialization library. The proof contains an
explicit recursor, a rewrite with the generalized induction hypothesis and
a reflected arithmetic identity.

## Constructing witnesses

For a goal `∃ x, P x`, the engine instantiates the predicate with a fresh
symbol and computes finite sets of solutions by the following rules.

1. Invert the first-order pattern in each fact. Repeated occurrences of
   the witness must match the same expression. A bound variable cannot
   escape its scope.
2. Normalize arithmetic equality boundaries to a polynomial in the
   witness and the remaining data. For `a*x + q = 0`, divide every
   coefficient of `-q` by `a` exactly. Reject negative coefficients for
   natural witnesses. For `a*x^k + b = 0`, binary search gives exact
   integral roots, including both signs when appropriate.
   Strict order on these discrete types adds one to the smaller side.
3. Construct inhabitants using the current locals and the inductive
   constructors of the domain. At each field, use the type obtained after
   instantiating earlier fields. `--height` bounds constructor depth.
4. For natural and integer domains, iterate magnitudes from zero to
   `--numerals` (default 16). A constructor chain and the corresponding
   numeral share one slot. This limit is independent of symbolic solutions.

For instance, `2*k + 2 = a*a + a*a + 4*b + 10` yields the expression
`a^2 + 2*b + 4` by division. The [proof](../examples/Witness.lean)
then uses reflection to check the instantiated equality.

Every solution requires a proof of the full predicate. A boundary from one
conjunct can fail another conjunct. A closed predicate whose decision reduces
to false eliminates just that candidate. Recursive composition uses the
introduction rules for conjunction, disjunction, equivalence and negation.
Each descent consumes one unit of a separate fuel initialized to
`--height + 1`. The complete enumeration does not depend on these rules.

Run `lake env lean --run Tests/Witness.lean` for positive and negative
examples and 22,528 comparisons with an incremental integer-root oracle.
