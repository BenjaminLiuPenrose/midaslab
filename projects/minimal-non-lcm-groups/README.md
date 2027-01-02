# The structure of minimal non-LCM p-groups

A finite group is an LCM-group when $o(x^ky)$ divides $\operatorname{lcm}(o(x^k),o(y))$ for all $x,y$ and $k$. Lazorec asks for the structure of a $p$-group that is not LCM although all its proper subgroups are.

**The Frattini subgroup and the orders on maximal subgroups decide it.** The Frattini quotient has order $p^2$, and the Frattini subgroup is LCM of exponent $p^k$ with $k\ge1$. Outside it, each maximal subgroup has a single element order, $p^k$ or $p^{k+1}$. At least two have the lower order and at least one has the higher. These conditions are also sufficient, and $k$ is unique.

[Paper](paper/MinimalNonLCM.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Mihai-Silviu Lazorec, [On some problems regarding LCM-groups](https://doi.org/10.1080/00927872.2026.2747763). Question 2.5, page 4 of https://arxiv.org/pdf/2602.06228v2#page=4.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `LCMBound`.

1. [`characterization`](Solution.lean). Lazorec (2026), Question 2.5. A finite `p`-group is a minimal non-LCM-group, with minimality among proper subgroups, exactly when it has the stated order pattern for some positive `k`.
2. [`unique_height`](Solution.lean). The integer `k` in the pattern is determined by the group.

## Scope and earlier work

This is an intrinsic structure theorem, not a classification up to isomorphism. Minimality concerns proper subgroups, as in the source, not proper sections. The Lean pattern bounds the exponent of the Frattini subgroup by $p^k$, and the exact value is proved in the library.

The version with all proper sections LCM was treated by [Mann](https://doi.org/10.1016/0021-8693%2876%2990030-2) and [Amiri, Kashuba and Lima](https://arxiv.org/pdf/2212.03104v3#page=6). Part of necessity also follows from [Flake and Thevis](https://publications.rwth-aachen.de/record/918248/files/918248.pdf#page=11). The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 9 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/examples.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
