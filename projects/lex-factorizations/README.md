# Factorization numbers do not reverse lexicographic order

[Research note](../prime-power-factorizations/paper/Factorizations.pdf) · [Lean statements and proofs](Solution.lean) · [Prior work and search limits](SOURCES.md)

The [open problem following Conjecture 6](https://arxiv.org/pdf/1502.04778#page=4) asks whether lexicographic comparison of two partitions of the same integer is equivalent to comparing the associated factorization numbers in the opposite order. **No.** Take the following two groups of order 64.

| Group | Type | Subgroups | Ordered factorizations |
|:---|:---|---:|---:|
| $C_4^3$ | $(2,2,2,0,0,0)$ | 129 | 4,387 |
| $C_8\times C_2^3$ | $(3,1,1,1,0,0)$ | 169 | 7,371 |

The largest exponent comes first in [the author’s convention, printed p. 119](https://www.math.uaic.ro/~martar/pdf/teza%20abilitare/teza%20abilitare.pdf#page=128). Both counts are for ordered pairs of subgroups with full sum. Neither disjointness nor properness is required.

## What is verified

Four files in [DiamondProof](DiamondProof) reuse the exact subgroup tables, certificates and decompositions from [our earlier subgroup project](https://github.com/BenjaminLiuPenrose/subgroup-diamonds/tree/1798300433cf4df0c8fcd7a8acd8e6267908678a). The new [order criterion](LexProof/Order.lean) records the proper upper bounds of each subgroup. Two subgroups sum to the whole group exactly when their records have no common bit. [Tally](LexProof/Tally.lean) proves the cardinality identity for ordered pairs. [Checks](LexProof/Checks.lean) performs the finite calculation inside the Lean kernel.

The first count disagrees with example (b) in [the rank-three preprint](https://arxiv.org/pdf/1604.04973#page=3). Its Corollary 4 gives the coefficient $8p^7$ in place of $7p^7$. The [note](../prime-power-factorizations/paper/Factorizations.pdf) explains this and proves the same strict reversal for every prime by a written argument. The formal counterexample at $p=2$ suffices to disprove the universal rule. The separate request for an arbitrary-rank procedure has [earlier work by Farrokhi](https://doi.org/10.22108/ijgt.2013.1599).

Run `python3 checks/enumerate.py` for an independent check by explicit sumsets. With SymPy installed, `python3 checks/polynomial.py` expands the two formulas. Lean uses neither calculation.

## Verification and credits

With Git, Elan and Python 3.10 or later, run the following from this project directory.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The solution is self-contained apart from the pinned Lean 4.36.0 and Mathlib dependencies. The verification script checks the three theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`, then runs `leanchecker` on every solution module. The separate [statement template](Challenge.lean) deliberately uses three `sorry` placeholders for [Comparator](comparator.json). It is outside the solution's import graph.

Benjamin Liu directed the research and maintains this project. OpenAI Codex agents developed the proofs, performed the searches and checks, and prepared the manuscript and code. The work has been reviewed by agents. No priority or human peer-review claim is made. Licensed under [Apache 2.0](LICENSE).
