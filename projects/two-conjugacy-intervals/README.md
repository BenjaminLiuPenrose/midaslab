# Two intervals covering the poset of subgroup classes

Order the conjugacy classes of subgroups of a finite group by inclusion of representatives. Tărnăuceanu asks which groups have proper nontrivial subgroups $M,N$ such that every subgroup is conjugate into $M$ or contains a conjugate of $N$.

**A finite permutation test characterizes them.** One may take $M$ maximal of prime-power index $p^a$ and $N$ of order $p$ inside any chosen Sylow $p$-subgroup. The test asks that stabilizers of certain sets of cosets fix a coset of $M$. The same stabilizers recover exactly the maximal subgroups containing no conjugate of $N$.

[Paper](paper/TwoIntervals.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Breaking points in the poset of conjugacy classes of subgroups of a finite group](https://doi.org/10.21136/CMJ.2019.0066-18). Equation (4), page 1083, and final open problem, page 1086. Author version https://www.math.uaic.ro/~martar/pdf/articole/articol%2098.pdf#page=6.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `TwoIntervals`.

1. [`classification`](Solution.lean). Tărnăuceanu (2019), final open problem. A finite group belongs to the class exactly when some nontrivial maximal subgroup of prime-power index passes the permutation test with a subgroup of prime order in a Sylow subgroup. Any Sylow subgroup at that prime may be used.
2. [`maximal_avoiding`](Solution.lean). For a `p`-subgroup `N`, the maximal subgroups containing no conjugate of `N` are exactly the maximal members of the family of set stabilizers.

## Scope and earlier work

This is a recognition theorem. Whether the source intended an explicit list of groups is uncertain. The test can involve many subsets, and no speed advantage is claimed. The simplifications for solvable groups and normal endpoints are proved in the paper only.

The argument combines standard facts on finite group actions and Sylow subgroups. See [tom Dieck, §§1.3 and 5.6](https://www.uni-math.gwdg.de/tammo/rep.pdf#page=84). The source solves the case $M=N$. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 4 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders.

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
