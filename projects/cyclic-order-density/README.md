# Density of the proportion of cyclic subgroups of order 1 or n

Fix $n>2$. Chhajer and Sharma ask whether the proportion of cyclic subgroups of order $1$ or $n$ is dense in $[0,1]$ as the finite group varies.

**Yes, for every $n>2$.** Taking products with a large power of a cyclic group of order $n$ leads to a limit that is multiplicative over suitable affine groups. Each new prime changes the limit by a small factor, and the sum of reciprocal primes diverges, so every interval is reached.

[Paper](paper/OrderDensity.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Vaibhav Chhajer and Palash Sharma, [Finite groups with mostly involuted cyclic subgroups](https://doi.org/10.1007/s13226-026-01029-y). Final open problem of Section 4, page 8 of https://arxiv.org/pdf/2508.00681#page=8.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `OrderDensity`.

1. [`density`](Solution.lean). For every integer `n > 2` the fractions are dense in the unit interval. This answers the final open problem of Chhajer and Sharma (2026). Both endpoints belong to the closure.

## Scope and earlier work

The theorem gives density. It does not determine which individual values occur. The case $n=2$ is due to the source.

The source proves $n=2$. Concentration of element orders in large powers follows [Lima and Garonzi, Theorem 3](https://arxiv.org/pdf/1707.07293#page=6). For even $n$ the source's dihedral products, combined with this concentration, would also suffice. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 9 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/examples.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
