# Orders of proper normal subgroups in arithmetic progression

Tărnăuceanu asks which finite groups have the orders of their proper normal subgroups in arithmetic progression. The trivial subgroup counts when proper, and progressions with one or two terms qualify.

**There are at most three terms.** A nontrivial finite group qualifies exactly when any two distinct intermediate normal subgroups are complementary direct factors, and intermediate orders $a<b$ satisfy $b=2a-1$. So the groups are simple, have a unique intermediate normal subgroup, or are products of two simple groups whose orders are equal or satisfy this relation.

[Paper](paper/NormalProgressions.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Arithmetic progressions in finite groups](https://doi.org/10.1142/S1793557122500966). Open problem on page 2250096-3. Author version https://www.math.uaic.ro/~martar/pdf/articole/articol%20114.pdf#page=3.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `NormalAP`.

1. [`classification`](Solution.lean). Tărnăuceanu (2022), open problem. The orders of proper normal subgroups of a nontrivial finite group form an arithmetic progression exactly under the two stated conditions.
2. [`all_groups`](Solution.lean). The same classification without assuming that the group is nontrivial. The trivial group has no proper subgroup, and the empty set is not counted as a progression.

## Scope and earlier work

The Lean statement uses complements and the numerical relation. The reformulation by chief length and products of simple groups is proved in the paper only. Whether two simple groups have orders $a$ and $2a-1$ is not examined. The proof is short.

The source treats the corresponding questions for all proper subgroups and all proper abelian subgroups. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 3 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders.

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
