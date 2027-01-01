# Two counterexamples to lexicographic decrease in subgroup lattices

The same two abelian groups of order 64 answer the last question of Problem 5.2 in two papers by Fodor and Tărnăuceanu. **Both counts increase** as the group type increases in lexicographic order.

| Group | Type | All diamonds | Convex diamonds |
|:--|:--|--:|--:|
| $C_4 \times C_4 \times C_4$ | $(2,2,2,0,0,0)$ | 861 | 189 |
| $C_8 \times C_2 \times C_2 \times C_2$ | $(3,1,1,1,0,0)$ | 2,177 | 497 |

[Research note (PDF)](paper/Diamonds.pdf) · [Lean statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Sources and prior work](SOURCES.md)

## What the two questions count

A diamond has a bottom, a top and three incomparable middle subgroups. The intersection of any two middle subgroups is the bottom, and their join is the top. Each set of five subgroups counts once. A convex diamond contains every subgroup between its bottom and top.

- [Fodor and Tărnăuceanu (2016), pp. 206 and 214](https://www.anstuocmath.ro/mathematics/ANALE2016VOL2/Fodor_D.G.__Tuarnuauceanu_M..pdf#page=10) ask whether the **total** diamond count strictly decreases.
- [Tărnăuceanu and Fodor (2013), pp. 106–108 and 111](https://inf.ucv.ro/~ami/index.php/ami/article/download/470/440#page=6) ask the same question for intervals isomorphic to the subgroup lattice of $C_p^2$. For $p=2$ these are precisely the **convex** diamonds. Indeed, a quotient of a finite abelian 2-group with an interval of length two has order four. The cyclic group of order four has only one proper nontrivial subgroup. The elementary abelian group has three.
- We use [the authors' type convention](https://arxiv.org/pdf/1805.11693#page=3). Write the exponents of the cyclic factors in nonincreasing order and pad with zeros on the right. The first parts already give $2<3$.

The counterexamples settle both universal strict-decrease questions. The preceding sentences in the two Problems 5.2 separately ask for extrema over all groups of a given order. These remain outside this work. The accompanying note gives a written argument for every prime and partition formulas for arbitrary rank. The formal verification covers the order-64 counterexamples.

## How the proof works

1. [Subgroups](DiamondProof/Subgroups.lean) interprets bit masks as actual additive subgroups and proves inclusion agrees with bit containment. For any subgroup $H$, choose a maximal listed subgroup $K$ inside it. If $K$ were proper, some $x$ in $H$ outside $K$ would have $2x$ in $K$, since the group has exponent dividing eight. [The finite checks](DiamondProof/MaskCheck.lean) certify that the larger subgroup $K\cup(x+K)$ is listed, a contradiction.
2. [Bounds](DiamondProof/Bounds.lean) interprets intersections of bit sets of common bounds as meets and joins. [Sorting](DiamondProof/Sort.lean) and [traversal](DiamondProof/Traversal.lean) prove that no admissible triple is skipped or repeated. A checked rank identity justifies dropping triples in different ranks.
3. [The cardinality proof](DiamondProof/Counterexample.lean) connects these triples to the [kernel computations](DiamondProof/DiamondCheck.lean). [Intervals](DiamondProof/Intervals.lean) proves the bijection with five-element sublattices, including the optional convexity condition.
4. [Types](DiamondProof/Types.lean) checks the decompositions via additive isomorphisms. [Solution](Solution.lean) proves `Diamonds.reversal`, `Diamonds.all_diamonds` and `Diamonds.convex_diamonds`.

## Reproduce

Use Elan, Git and Python 3.10 or later. The project pins Lean 4.36.0 and Mathlib in the manifest.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
python3 checks/check_subgroups.py
```

The computation can take several minutes. The verification script uses one process per module and checks for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. On a memory-constrained machine run the build with `LEAN_NUM_THREADS=1 lake build Solution`. The separate [Python check](checks/check_subgroups.py) generates subgroups by adjoining cyclic subgroups and computes joins by explicit sumsets. Lean does not trust its output.

For statement comparison, `lake build Challenge` builds a stand-alone Mathlib-only copy of the three statements. It deliberately leaves their proofs as `sorry` following the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate). The solution has no placeholders and never imports Challenge. [Comparator configuration](comparator.json) specifies the declarations to compare. Local checks alone establish no registry status.

## Credits and scope

Benjamin Liu directed the research. OpenAI Codex agents (GPT-6) searched for questions and prior work, found the examples, developed the proofs, produced the Lean code and manuscript, and checked the results. Separate agents audited the definitions and calculations. No human peer review, prior-author endorsement, or priority claim is asserted. [Formalization metadata](formalization.yaml) records the scope and provenance.

Licensed under [Apache-2.0](LICENSE).
