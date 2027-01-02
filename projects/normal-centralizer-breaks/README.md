# Breaking points among centralizers of normal subgroups

Tărnăuceanu asks which groups have a breaking point among the centralizers of normal subgroups: one strictly between the center and the group that is comparable with every other such centralizer.

**A test on elements decides the question for every group.** Join $x$ to $y$ when some element commutes with all conjugates of $y$ but not with all conjugates of $x$. A breaking point exists exactly when some noncentral $x$ commutes with all conjugates of everything reachable from it. For finite groups, the multiset of the numbers $d(x)$ of elements commuting with every conjugate of $x$ already determines all the breaking points.

[Paper](paper/NormalBreaks.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Breaking points in centralizer lattices](https://doi.org/10.1016/j.crma.2018.06.006). Final open problem, page 844, https://www.numdam.org/item/CRMATH_2018__356_8_843_0.pdf#page=2.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `NormalBreak`.

1. [`classification`](BreakingProof/Classification.lean). Tărnăuceanu (2018), final open problem, for an arbitrary group. A breaking point exists exactly when some noncentral element passes the path test.
2. [`reconstruction`](Solution.lean). For a finite group the breaking points are exactly the sets `high G t` at thresholds passing the numerical test.
3. [`numerical`](Solution.lean). The values of `d` alone decide whether a finite group has a breaking point.

## Scope and earlier work

The answer is a recognition criterion on elements. It is not a list of isomorphism types. The linear-time remark and the comparison with matrix theory are in the paper only.

The row-sum inequality goes back to [Ryser](https://doi.org/10.4153/CJM-1960-040-0), and [Deiters and Erné](https://doi.org/10.1007/s00012-009-2141-1) treat related lattice decompositions of contexts. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 5 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/examples.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
