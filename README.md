# Universal Proof Search Engine

A Lean 4 proof search engine under development. The design uses exact deduction
and fair certificate enumeration. The goal is to generate proofs and check them
in Lean without learned policies, relevance cutoffs, or a remote prover.

## First milestone

The [enumerator](UniversalProofSearch/Enumeration.lean) assigns each finite
ordered binary tree a size layer and a rank. A layer is a compact sum of
Cartesian products, so workers can unrank individual trees independently.
The first layers have 1, 1, 2, 5, 14, 42 and 132 elements.

Lean checks theorems about coverage, revisiting each tree with increasing
allowances, and assigning ranks to workers. These are properties of the
enumeration. The certificate interpreter and the end-to-end checker are
separate components.

With [Elan](https://lean-lang.org/install/) installed, run

```sh
lake build
lake env lean --run Tests/Enumeration.lean
```

No third-party Lean packages are needed. The compiler version is pinned in
`lean-toolchain`.

The [certificate grammar](docs/Certificates.md) now has checked encoding and
coverage proofs, a kernel interpreter and a transitive axiom audit. Run
`lake env lean --run Tests/Kernel.lean` to test that boundary.
