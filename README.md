# Universal Proof Search Engine

UPSE searches for a proof of a closed Lean 4 proposition. It emits a Lean file,
checks the candidate directly with the kernel, and replays the emitted
declaration in the original environment. A successful file can be checked by
ordinary Lean without this project.

## Run

Install [Elan](https://lean-lang.org/install/), then run these commands at the
repository root. The compiler is pinned in `lean-toolchain`. No external Lean
packages, network service or trained model are required.

```sh
lake build
lake exe upse --name keepLeft --jobs 2 --output Proof.lean '∀ p q : Prop, p → q → p'
lean Proof.lean
```

See [the generated theorem](examples/KeepLeft.lean). Omit `--output` to print the
source. Existing output files are preserved.

```sh
lake exe upse --json '∀ p : Prop, p → p'
lake exe upse --unbounded --jobs 2 '∀ p q : Prop, p → q → p'
lake exe upse --max-size 8 'False'
lake exe upse --help
```

The default size limit is 10. A bounded search can return `unknown` or
`timeout`. Neither implies falsehood. With `--unbounded` the enumerator has no
last layer. It can run forever. The number of trees grows at the Catalan rate.

## Many requests

Use the JSON Lines interface to pay the cost of loading Lean once. Each line
uses the same imports and a fresh proof environment. Errors are local to one
request. Responses include a proof, axiom dependencies, an enumeration
address, counters, and separate elaboration, search and replay times in
microseconds. Single-request exit codes are 0 for a proof, 1 for a budget
limit and 2 for errors.

```sh
lake exe upse --batch --import Init <<'JSON'
{"goal":"∀ p : Prop, p → p"}
{"name":"keepLeft","goal":"∀ p q : Prop, p → q → p"}
JSON
```

Treat input as trusted Lean source. Lean term elaboration and imports can
execute programs. This CLI is for local use and provides no sandbox.

## Guarantees and tests

Read [Certificate coverage](docs/Certificates.md) for the formal grammar,
fairness argument, assumptions and limits. The implementation uses exact
deduction and a random-access enumeration. It has no learned policy or
relevance cutoff.

```sh
lake env lean --run Tests/Enumeration.lean
lake env lean --run Tests/Kernel.lean
lake env lean --run Tests/Exhaustive.lean
```

The default engine runs [typed saturation](docs/Deduction.md) before the
exhaustive traversal. Use `--engine enumeration` to inspect the universal
schedule alone or `--engine closure` to measure the finite deduction rules.
Run `lake env lean --run Tests/Closure.lean` to check implication cycles,
existential witnesses, projections, and shared proof terms.

The propositional engines have separate `--engine sequent` and `--engine bdd`
modes. The default uses the decision diagram to validate Boolean equivalence
and reconstructs a shorter proof with reusable sequent lemmas. After building,
`python3 Tests/truth_tables.py --count 5000` compares the results against
independent truth tables (Python 3.10 or later).
