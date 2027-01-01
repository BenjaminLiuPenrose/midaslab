# MidasLab · Mathematics by Benjamin Liu

[![Verify Lean proofs](https://github.com/BenjaminLiuPenrose/midaslab/actions/workflows/verify.yml/badge.svg)](https://github.com/BenjaminLiuPenrose/midaslab/actions/workflows/verify.yml)
[Releases](https://github.com/BenjaminLiuPenrose/midaslab/releases) · [Catalog (JSON)](catalog.json) · [Verification records](verification) · [Citation](CITATION.cff) · [Adding a result](CONTRIBUTING.md)

A collection of mathematical results with reproducible Lean 4 proofs. Each entry links the question, the precise statement proved and the proof files. The projects build independently with their own pinned dependencies.

| ID | Project | Contribution | Materials |
|:---|:---|:---|:---|
| M0012 | [Two relative subgroup degrees](projects/two-degree-obstructions) | Three necessary conditions in Lean. The full classification is a written draft | [Paper](projects/two-degree-obstructions/paper/Classification.pdf) · [Proofs](projects/two-degree-obstructions/Solution.lean) · [Source audit](projects/two-degree-obstructions/SOURCES.md) |
| M0011 | [Relative cyclic subgroup degrees](projects/cyclic-relative-gap) | No finite group has exactly two relative cyclic subgroup commutativity degrees | [Paper](projects/cyclic-relative-gap/paper/CyclicGap.pdf) · [Proofs](projects/cyclic-relative-gap/Solution.lean) · [Source audit](projects/cyclic-relative-gap/SOURCES.md) |
| M0010 | [Relative subgroup degrees](projects/nilpotent-relative-degrees) | A finite nilpotent group cannot have exactly two relative subgroup commutativity degrees | [Paper](projects/nilpotent-relative-degrees/paper/TwoDegrees.pdf) · [Proofs](projects/nilpotent-relative-degrees/Solution.lean) · [Source audit](projects/nilpotent-relative-degrees/SOURCES.md) |
| M0009 | [Equal subgroup commutativity degrees](projects/equal-subgroup-degrees) | Both probabilities equal $5/6$ at order 96 and their common values are dense in $[0,1]$ | [Paper](projects/equal-subgroup-degrees/paper/EqualDegrees.pdf) · [Proofs](projects/equal-subgroup-degrees/Solution.lean) · [Source audit](projects/equal-subgroup-degrees/SOURCES.md) |
| M0008 | [Absolute centers](projects/absolute-centers) | Every finite abelian group is completely $L$-realisable | [Paper](projects/absolute-centers/paper/AbsoluteCenters.pdf) · [Proofs](projects/absolute-centers/Solution.lean) · [Source audit](projects/absolute-centers/SOURCES.md) |
| M0007 | [Perfect totient groups](projects/perfect-totient-groups) | A noncyclic perfect totient group can have order that fails the integer condition | [Paper](projects/perfect-totient-groups/paper/PerfectTotient.pdf) · [Proofs](projects/perfect-totient-groups/Solution.lean) · [Source audit](projects/perfect-totient-groups/SOURCES.md) |
| M0006 | [Generators and subgroup intervals](projects/tracey-generators) | Two cases of Tracey’s theorem and four subgroup interval results | [Generators](projects/tracey-generators/paper/Tracey.pdf) · [Intervals](projects/tracey-generators/paper/Intervals.pdf) · [Proofs](projects/tracey-generators/Solution.lean) · [Local checks](projects/tracey-generators/checks/verification.txt) |
| M0005 | [Minimum cyclicity degree](projects/cyclicity-degree) | The elementary abelian group uniquely minimizes the fraction of cyclic subgroups at each prime-power order | [Paper](projects/cyclicity-degree/paper/Cyclicity.pdf) · [Proofs](projects/cyclicity-degree/Solution.lean) · [Source audit](projects/cyclicity-degree/SOURCES.md) |
| M0004 | [Lexicographic ordering](projects/lex-factorizations) | A counterexample to the proposed ordering of abelian groups by factorization number | [Proofs](projects/lex-factorizations/Solution.lean) · [Source audit](projects/lex-factorizations/SOURCES.md) · [Verification](verification/M0004.json) |
| M0003 | [Factorizations of finite p-groups](projects/prime-power-factorizations) | Conjecture 6 proved with a unique maximizer and bounds at fixed factor orders | [Paper](projects/prime-power-factorizations/paper/Factorizations.pdf) · [Proofs](projects/prime-power-factorizations/Solution.lean) · [Verification](verification/M0003.json) |
| M0002 | [Subgroup diamonds](projects/subgroup-diamonds) | Two strict-decrease conjectures disproved by the same pair of groups | [Paper](projects/subgroup-diamonds/paper/Diamonds.pdf) · [Proofs](projects/subgroup-diamonds/Solution.lean) · [Verification](verification/M0002.json) |
| M0001 | [Erdős #1151 · Chebyshev interpolation](projects/erdos-1151-chebyshev-nodes) | Formalization of three known obstructions | [Statements](projects/erdos-1151-chebyshev-nodes/README.md#statements) · [Proofs](projects/erdos-1151-chebyshev-nodes/Solution.lean) · [Verification](verification/M0001.json) |

## M0012 · Necessary conditions for two relative subgroup degrees

[Lazorec and Tărnăuceanu, Problem 2.6](https://publi.math.unideb.hu/paper/2285/download/10_5486_PMD_2019_8290.pdf#page=7) asks which finite groups have exactly two relative subgroup commutativity degrees. The proposed list consists of direct products of $S_3$ with a group of order coprime to six in which every pair of subgroups permutes.

The [Lean proofs](projects/two-degree-obstructions/Solution.lean) give three necessary conditions. In particular, if a $p$-subgroup fails to permute with another subgroup, it maps onto a quotient of order $p$. The [paper](projects/two-degree-obstructions/paper/Classification.pdf) gives a written argument for the full classification. The count forcing a copy of $S_3$ and the final splitting argument still need Lean verification.

## M0011 · Relative cyclic subgroup degrees

Fix a finite group $G$. For each subgroup $H$, choose a cyclic subgroup of $H$ and a cyclic subgroup of $G$ independently and uniformly. [Lazorec, Conjecture 3.10](https://www.pmf.ni.ac.rs/filomat-content/2019/33-13/33-13-4-10215.pdf#page=9) predicts that the probability of the two subgroups permuting never takes exactly two values.

The [Lean proof](projects/cyclic-relative-gap/Solution.lean) establishes the conjecture for every finite group. If any pair of cyclic subgroups fails to permute, then some proper subgroup gives a third probability, distinct from both one and the probability at $G$. The [source audit](projects/cyclic-relative-gap/SOURCES.md) describes the prior results. M0010 treats the different experiment of choosing from all subgroups.

## M0010 · Relative subgroup commutativity degrees

Fix a finite group $G$. For each $H\le G$, choose a subgroup of $H$ and a subgroup of $G$ independently and uniformly. [Lazorec and Tărnăuceanu, Problem 2.7](https://publi.math.unideb.hu/paper/2285/download/10_5486_PMD_2019_8290.pdf#page=7) asks whether the probability that the chosen subgroups permute can take exactly two values when $G$ is nilpotent.

**No.** Either the probability is always one or at least three distinct values occur. The [Lean proof](projects/nilpotent-relative-degrees/Solution.lean) shows that two values would force the numbers of subgroups of a Sylow group and of one of its maximal subgroups to be divisible by the same prime. Those counts differ by one modulo that prime. The classification in Problem 2.6 remains outside this result. See the [source audit](projects/nilpotent-relative-degrees/SOURCES.md) for related work.

## M0009 · Equal subgroup commutativity degrees

[Tărnăuceanu and Lazorec, Problem 5.4](https://www.math.uaic.ro/~martar/pdf/articole/articol%2084.pdf#page=15) asks whether two random subgroups can have the same probability of satisfying $HK=KH$ as two random cyclic subgroups, with that probability below one.

For a group of order 96 the counts are **21,870 of 26,244** ordered pairs of subgroups and **1,920 of 2,304** ordered pairs of cyclic subgroups. Both ratios equal $5/6$. The [Lean proof](projects/equal-subgroup-degrees/Solution.lean) gives an infinite family of non-nilpotent groups with exact equality and common values dense in $[0,1]$. Earlier formulas already imply separate density. The [source audit](projects/equal-subgroup-degrees/SOURCES.md) discusses those formulas and the limits of the priority search.

## M0008 · Absolute centers

The absolute center $L(H)$ consists of the elements fixed by every automorphism of $H$. [Fasolă and Tărnăuceanu (2024), p. 1827](https://www.math.uaic.ro/~martar/pdf/articole/articol%20134.pdf#page=3) conjectured that every finite abelian group $A$ admits a finite group $H$ with $L(H)\cong A$ such that the absolute centers of the subgroups of $H$ realize **exactly the subgroup types of $A$**.

The [proof](projects/absolute-centers/Solution.lean) constructs one such $H$ as a semidirect product with a cyclic normal subgroup of odd squarefree order. The [source audit](projects/absolute-centers/SOURCES.md) discusses an earlier report of ordinary realization. Priority for the complete result remains unconfirmed.

## M0007 · Perfect totient groups

[Tărnăuceanu (2025), p. 68](https://pubs.ub.ro/uploads/articole/5962/1771576782_0582434323e658c1c734.pdf#page=4) asks whether a perfect totient group can have an order that is not a perfect totient number. **Yes.** In a nonabelian nilpotent group of order 8,019, exactly 5,940 elements have order equal to the exponent, 99. Summing the totient sequence from 5,940 through the first 1 gives 8,019. Starting instead at the ordinary totient of 8,019 gives a sum of 6,811.

The [Lean proof](projects/perfect-totient-groups/Solution.lean) also gives an abelian example of order 349,695. The [minimum-order proofs](projects/perfect-totient-groups/Minimum.md) use separate group-theoretic arguments and finite computations.

## M0006 · Generators and subgroup intervals

[Tracey's Theorem 1.1](https://arxiv.org/pdf/1506.04256#page=1) bounds the number of generators by one plus the largest prime exponent in the permutation degree. Lean proves the bound for **solvable minimally transitive groups** and for **minimally transitive groups of prime-power degree**. The [general reduction](projects/tracey-generators/Overgroups/ReductionToCrowns.lean) still requires four group-theoretic results.

The [companion paper](projects/tracey-generators/paper/Intervals.pdf) counts all subgroups between $H$ and $G$, including both endpoints. Write $n=[G:H]$ and let $\Omega(n)$ count prime factors with multiplicity. Lean proves the [displayed bound](https://arxiv.org/pdf/2505.00413#page=2) with exponent $\Omega(n)$, the stronger bound $n^{(\Omega(n)+13)/4}$ for solvable groups or indices with at most four distinct prime divisors, and examples showing the leading coefficient is sharp. The [general quarter bound](https://arxiv.org/pdf/2609.10343#page=2) uses Tracey's published theorem as a hypothesis in Lean. The comparator checks six unconditional statements.

## M0005 · Minimum cyclicity degree

For a group of order $p^n$, which isomorphism class has the smallest fraction of cyclic subgroups? The unique minimizer is $(C_p)^n$. The proof covers **all finite groups of that order**, including nonabelian groups.

The abelian case is [Conjecture 4.0.5(b) in the original preprint](https://arxiv.org/pdf/1406.6899v1#page=18) and [Conjecture 37(b) in Tărnăuceanu's thesis](https://www.math.uaic.ro/~martar/pdf/teza%20abilitare/teza%20abilitare.pdf#page=125). The conjecture was omitted from the revised article. The [source audit](projects/cyclicity-degree/SOURCES.md) describes the limits of the priority search.

## M0003 and M0004 · Subgroup factorizations

How many ordered pairs of subgroups $H,K$ satisfy $HK=G$? [Tărnăuceanu’s paper, p. 6](https://combinatorialpress.com/article/ars/Volume%20128/volume-128-paper-1.pdf#page=4) asks two related questions.

* **Conjecture 6 holds.** The elementary abelian group is the unique maximizer up to isomorphism at every prime-power order. The injection preserves both factor sizes, even when the source group is nonabelian.
* **The lexicographic rule fails.** At order 64, the groups in the next table have 4,387 and 7,371 ordered factorizations respectively. The [joint paper](projects/prime-power-factorizations/paper/Factorizations.pdf) gives a written extension to all primes. Lean verifies the full maximum theorem and the order-64 disproof.

## M0002 · Two counterexamples in subgroup lattices

Do diamond counts strictly decrease as the type of an abelian group of fixed order increases lexicographically? The last questions in Problem 5.2 of [Fodor and Tărnăuceanu (2016)](https://arxiv.org/pdf/1312.1429#page=11) and [Tărnăuceanu and Fodor (2013)](https://inf.ucv.ro/~ami/index.php/ami/article/download/470/440#page=6) concern all diamonds and convex diamonds respectively. **Both answers are no.** For these groups of order 64, both counts increase.

| Group | Type, omitting trailing zeros | All diamonds | Convex diamonds |
|:---|:---|---:|---:|
| $C_4^3$ | $(2,2,2)$ | 861 | 189 |
| $C_8 \times C_2^3$ | $(3,1,1,1)$ | 2,177 | 497 |

Lean verifies the order-64 counterexamples. The [paper](projects/subgroup-diamonds/paper/Diamonds.pdf) also gives a written argument for every prime. The separate questions about extrema are outside this result. See [sources and prior work](projects/subgroup-diamonds/SOURCES.md).

## M0001 · Three obstructions for Chebyshev interpolation

[Erdős #1151](https://www.erdosproblems.com/1151) asks about sets of subsequential limits of interpolating polynomials. Every odd row of Chebyshev nodes contains zero, so at zero the interpolants take the value $f(0)$ infinitely often. This rules out the empty target there.

The project also proves that a closed domain of finite clustering must be the whole interval, and that no single function has exactly the two cluster values −1 and 1 at every point. These are three consequences of [Przemek Chojecki’s work](https://www.ulam.ai/research/erdos1151.pdf). [Nicolas Fernando Martini’s earlier Lean development](https://github.com/rolottr/erdos-1151-cluster-sets/tree/4d949636cb15c36f37688591bac86b4036d538cc) includes these conclusions. This entry covers only those three statements and makes no priority claim.

## Reproduce the proofs

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. From the root of a full clone, run the following commands.

```sh
python3 tools/verify.py --index-only --history
python3 tools/verify.py --fetch
```

To build just one project, add its ID, for example `python3 tools/verify.py M0002 --fetch`. Use `--replay` to replay each solution module with `leanchecker`. If memory is limited, set `LEAN_NUM_THREADS=1`. Source ZIPs work without the optional `--history` check.

The build checks each cataloged `Solution.lean` theorem against an allowlist of `propext`, `Classical.choice` and `Quot.sound`. The separate `Challenge.lean` files intentionally contain `sorry` placeholders for statement comparison. The solutions do not import those templates.

## Publication and provenance

The complete Git histories of the two original imports are part of this repository. The [catalog](catalog.json) records exact theorem names and the verified source commits. For projects with a recorded verification commit, CI compares the project directory with its verified Git tree before building the proofs.

Palomar ran independent mechanical checks on the pinned commits for [M0009](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53146537807), [M0008](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53132471537), [M0007](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53115385763), [M0006](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53121933577), [M0005](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53125545865), [M0004](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53099487067), [M0003](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53099039484), [M0002](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53085616038) and [M0001](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51948603544). The [summaries](verification) include the SHA-256 digests of the original reports. Mechanical verification alone establishes neither peer review nor permanent registry inclusion.

Benjamin Liu directed the projects and maintains the collection. OpenAI Codex agents contributed to research, proof development, verification and writing. See each project for its credits. The organization of the collection draws on [Clare Lab’s mathematics repository](https://github.com/clareLab/math).

Cite the [versioned release](https://github.com/BenjaminLiuPenrose/midaslab/releases), the project ID and the original mathematical sources. Licensed under [Apache 2.0](LICENSE).
