"""Compare proof search with an independent finite truth-table evaluator."""

import argparse
import itertools
import json
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ROWS = tuple(itertools.product((False, True), repeat=3))
MASK = (1 << len(ROWS)) - 1
ATOMS = [
    (name, sum(row[i] << j for j, row in enumerate(ROWS))) for i, name in enumerate("pqr")
] + [("True", MASK), ("False", 0)]


def formula(rng, depth):
    if depth == 0 or rng.random() < 0.19:
        return rng.choice(ATOMS)
    op = rng.choice("→∨∧↔=¬")
    a, x = formula(rng, depth - 1)
    if op == "¬":
        return f"(¬{a})", x ^ MASK
    b, y = formula(rng, depth - 1)
    column = {
        "→": (x ^ MASK) | y,
        "∨": x | y,
        "∧": x & y,
        "↔": MASK ^ x ^ y,
        "=": MASK ^ x ^ y,
    }[op]
    return f"({a} {op} {b})", column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=7142)
    parser.add_argument("--engine", choices=("all", "bdd"), default="all")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    cases = {}
    while len(cases) < args.count:
        expr, value = formula(rng, rng.randrange(1, 5))
        cases[f"∀ p q r : Prop, {expr}"] = value == MASK
    run = subprocess.run(
        [ROOT / ".lake/build/bin/upse", "--import", "Init", "--batch",
         "--max-size", "0", "--engine", args.engine],
        input="".join(json.dumps({"goal": goal}) + "\n" for goal in cases),
        text=True, stdout=subprocess.PIPE, check=True, cwd=ROOT,
    )
    for (goal, valid), line in zip(cases.items(), run.stdout.splitlines(), strict=True):
        result = json.loads(line)
        expected = "proved" if valid else "unknown"
        if result.get("status") != expected or result.get("goal") != goal:
            raise RuntimeError(f"{goal}: expected {expected}, got {line[:500]}")
        if valid and not result.get("source"):
            raise RuntimeError(f"{goal}: missing source")
    print(f"Matched {len(cases)} truth tables, including {sum(cases.values())} tautologies.")


if __name__ == "__main__":
    main()
