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
