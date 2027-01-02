# Squares of cyclic groups with perfect subgroup order subsets

A finite group has perfect subgroup order subsets when, for each order of a subgroup, the number of subgroups of that order divides the group order. Tărnăuceanu asks for all positive $n$ such that $\mathbb Z_n\times\mathbb Z_n$ has this property.

**A terminating search gives all solutions with each exact power of two.** There is no bound on $n$ or its prime factors in the input. Up to $10^{3000}$ the solutions are $1$, $6$ and $840$. For each positive $d$, only finitely many solutions are not divisible by $d$. **It remains open whether any further solution exists.**

[Paper](paper/CyclicSquares.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Addendum to “On finite groups with perfect subgroup order subsets”](https://www.math.uaic.ro/~martar/pdf/articole/articol%2094.pdf#page=3). Section 3, page 19, Int. J. Open Problems Compt. Math. 10(3) (2017), 17–19.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `Square`.

1. [`original`](Solution.lean). Tărnăuceanu (2017), Section 3. The square of the cyclic group of positive order `n` has perfect subgroup order subsets exactly when `n` is output by the finite search for some exponent of two.
2. [`initial_segment`](Solution.lean). The only solutions up to `10^3000` are `1`, `6` and `840`.
3. [`finite_exceptions`](SquareProof/Cutoff.lean). For each positive `d`, only finitely many positive solutions fail to be divisible by `d`. This does not decide whether the set of all solutions is finite.

## Scope and earlier work

This is a parametrization by finite searches. It does not decide whether there is a solution beyond 840, and the search can be impractical for large powers of two. The initial segment is proved by forced divisibility and kernel arithmetic.

The reduction to $\operatorname{lcm}_{d\mid n}\sigma(d)\mid n^2$ follows from known subgroup counts, see [Tóth, Corollary 4.4](https://arxiv.org/pdf/1312.1485#page=6) and [OEIS A069934](https://oeis.org/A069934). The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 12 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/generate.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
