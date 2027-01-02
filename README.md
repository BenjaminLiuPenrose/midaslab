# MidasLab · Mathematics by Benjamin Liu

[![Verify Lean proofs](https://github.com/BenjaminLiuPenrose/midaslab/actions/workflows/verify.yml/badge.svg)](https://github.com/BenjaminLiuPenrose/midaslab/actions/workflows/verify.yml)
[Releases](https://github.com/BenjaminLiuPenrose/midaslab/releases) · [Catalog (JSON)](catalog.json) · [Verification records](verification) · [Citation](CITATION.cff) · [Adding a result](CONTRIBUTING.md)

A collection of mathematical results with reproducible Lean 4 proofs. Each entry links the question, the precise statement proved and the proof files. The projects build independently with their own pinned dependencies.

| ID | Project | Contribution | Materials |
|:---|:---|:---|:---|
| M0025 | [The structure of minimal non-LCM p-groups](projects/minimal-non-lcm-groups) | Minimal non-LCM $p$-groups characterized by their Frattini subgroup and element orders | [Paper](projects/minimal-non-lcm-groups/paper/MinimalNonLCM.pdf) · [Proofs](projects/minimal-non-lcm-groups/Solution.lean) · [Source audit](projects/minimal-non-lcm-groups/SOURCES.md) |
| M0024 | [Density of the proportion of cyclic subgroups of order 1 or n](projects/cyclic-order-density) | For each $n>2$ the proportion of cyclic subgroups of order $1$ or $n$ is dense in $[0,1]$ | [Paper](projects/cyclic-order-density/paper/OrderDensity.pdf) · [Proofs](projects/cyclic-order-density/Solution.lean) · [Source audit](projects/cyclic-order-density/SOURCES.md) |
| M0023 | [Counting covers of finite Hamiltonian groups by proper subgroups](projects/hamiltonian-subgroup-covers) | Exact formulas for the number of covers by $r$ proper subgroups, for every $r$ | [Paper](projects/hamiltonian-subgroup-covers/paper/HamiltonianCovers.pdf) · [Proofs](projects/hamiltonian-subgroup-covers/Solution.lean) · [Source audit](projects/hamiltonian-subgroup-covers/SOURCES.md) |
| M0022 | [Cyclic subgroup commutativity degrees of metacyclic groups](projects/metacyclic-cyclic-commutativity) | An explicit divisor sum for every finite metacyclic group | [Paper](projects/metacyclic-cyclic-commutativity/paper/MetacyclicDegrees.pdf) · [Proofs](projects/metacyclic-cyclic-commutativity/Solution.lean) · [Source audit](projects/metacyclic-cyclic-commutativity/SOURCES.md) |
| M0021 | [Squares of cyclic groups with perfect subgroup order subsets](projects/cyclic-square-psos) | A finite search for each power of two, and the full list $1,6,840$ up to $10^{3000}$ | [Paper](projects/cyclic-square-psos/paper/CyclicSquares.pdf) · [Proofs](projects/cyclic-square-psos/Solution.lean) · [Source audit](projects/cyclic-square-psos/SOURCES.md) |
| M0020 | [Two intervals covering the poset of subgroup classes](projects/two-conjugacy-intervals) | A permutation criterion for two intervals to cover all conjugacy classes of subgroups | [Paper](projects/two-conjugacy-intervals/paper/TwoIntervals.pdf) · [Proofs](projects/two-conjugacy-intervals/Solution.lean) · [Source audit](projects/two-conjugacy-intervals/SOURCES.md) |
| M0019 | [Posets of subgroup exponents](projects/exponent-class-posets) | Criteria for the exponent classes of subgroups to form a poset or a lattice, with a sharp bound | [Paper](projects/exponent-class-posets/paper/ExponentPosets.pdf) · [Proofs](projects/exponent-class-posets/Solution.lean) · [Source audit](projects/exponent-class-posets/SOURCES.md) |
| M0018 | [Breaking points among centralizers of normal subgroups](projects/normal-centralizer-breaks) | A path test for all groups and a numerical test for finite groups | [Paper](projects/normal-centralizer-breaks/paper/NormalBreaks.pdf) · [Proofs](projects/normal-centralizer-breaks/Solution.lean) · [Source audit](projects/normal-centralizer-breaks/SOURCES.md) |
| M0017 | [Orders of proper normal subgroups in arithmetic progression](projects/normal-order-progressions) | A classification of finite groups whose proper normal subgroup orders form an arithmetic progression | [Paper](projects/normal-order-progressions/paper/NormalProgressions.pdf) · [Proofs](projects/normal-order-progressions/Solution.lean) · [Source audit](projects/normal-order-progressions/SOURCES.md) |
| M0016 | [Characteristic subgroup lattices of direct products](projects/characteristic-product-lattices) | A criterion for the characteristic subgroup lattice of $H\times K$ to factor, including abstract isomorphisms | [Paper](projects/characteristic-product-lattices/paper/CharacteristicProducts.pdf) · [Proofs](projects/characteristic-product-lattices/Solution.lean) · [Source audit](projects/characteristic-product-lattices/SOURCES.md) |
| M0015 | [Prime-power orders with exactly two Chermak–Delgado measures](projects/two-chermak-delgado-measures) | Groups of order $p^n$ with exactly two Chermak–Delgado measures exist exactly for odd $n$ | [Paper](projects/two-chermak-delgado-measures/paper/TwoMeasures.pdf) · [Proofs](projects/two-chermak-delgado-measures/Solution.lean) · [Source audit](projects/two-chermak-delgado-measures/SOURCES.md) |
| M0014 | [Every rational number in (0,1] is a cyclicity degree](projects/rational-cyclicity-degrees) | Every rational number in $(0,1]$ is the fraction of cyclic subgroups of some finite group | [Paper](projects/rational-cyclicity-degrees/paper/RationalCyclicity.pdf) · [Proofs](projects/rational-cyclicity-degrees/Solution.lean) · [Source audit](projects/rational-cyclicity-degrees/SOURCES.md) |
| M0013 | [The smallest nonabelian group with a complete integral](projects/complete-integrals) | $A_4$ is the unique nonabelian finite group of least order with a complete integral | [Paper](projects/complete-integrals/paper/CompleteIntegral.pdf) · [Proofs](projects/complete-integrals/Solution.lean) · [Source audit](projects/complete-integrals/SOURCES.md) |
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

## M0025 · The structure of minimal non-LCM p-groups

A finite group is an LCM-group when $o(x^ky)$ divides $\operatorname{lcm}(o(x^k),o(y))$ for all $x,y$ and $k$. Lazorec asks for the structure of a $p$-group that is not LCM although all its proper subgroups are.

**The Frattini subgroup and the orders on maximal subgroups decide it.** The Frattini quotient has order $p^2$, and the Frattini subgroup is LCM of exponent $p^k$ with $k\ge1$. Outside it, each maximal subgroup has a single element order, $p^k$ or $p^{k+1}$. At least two have the lower order and at least one has the higher. These conditions are also sufficient, and $k$ is unique. See the [Lean proof](projects/minimal-non-lcm-groups/Solution.lean) and the [source audit](projects/minimal-non-lcm-groups/SOURCES.md).

## M0024 · Density of the proportion of cyclic subgroups of order 1 or n

Fix $n>2$. Chhajer and Sharma ask whether the proportion of cyclic subgroups of order $1$ or $n$ is dense in $[0,1]$ as the finite group varies.

**Yes, for every $n>2$.** Taking products with a large power of a cyclic group of order $n$ leads to a limit that is multiplicative over suitable affine groups. Each new prime changes the limit by a small factor, and the sum of reciprocal primes diverges, so every interval is reached. See the [Lean proof](projects/cyclic-order-density/Solution.lean) and the [source audit](projects/cyclic-order-density/SOURCES.md).

## M0023 · Counting covers of finite Hamiltonian groups by proper subgroups

Tărnăuceanu asks for the number of ways to write a finite Hamiltonian group as a union of $r$ proper subgroups, for arbitrary $r\ge 3$. Covers are unordered sets of distinct subgroups, and redundant members are allowed.

**For each $r$, a fixed finite table gives the count for all such groups.** The input consists of the cyclic factors, the group order and the number of subgroups. A first reduction bounds the exponent of each cyclic $p$-factor by $\lfloor (r-2)/(p-1)\rfloor$. The second formula counts families by their members of small index. See the [Lean proof](projects/hamiltonian-subgroup-covers/Solution.lean) and the [source audit](projects/hamiltonian-subgroup-covers/SOURCES.md).

## M0022 · Cyclic subgroup commutativity degrees of metacyclic groups

The cyclic subgroup commutativity degree is the probability that two uniformly chosen cyclic subgroups permute. Tărnăuceanu and Lazorec ask for an explicit computation for ZM-groups or, more generally, arbitrary finite metacyclic groups.

**A weighted double sum evaluates it in general.** For a cyclic normal subgroup of order $m$ with cyclic quotient of order $n$, each sum has $m\tau(n)$ rows. Each pair of rows is tested using a commutator and a few powers and element orders. Nonsplit extensions are included, and no subgroup enumeration is needed. See the [Lean proof](projects/metacyclic-cyclic-commutativity/Solution.lean) and the [source audit](projects/metacyclic-cyclic-commutativity/SOURCES.md).

## M0021 · Squares of cyclic groups with perfect subgroup order subsets

A finite group has perfect subgroup order subsets when, for each order of a subgroup, the number of subgroups of that order divides the group order. Tărnăuceanu asks for all positive $n$ such that $\mathbb Z_n\times\mathbb Z_n$ has this property.

**A terminating search gives all solutions with each exact power of two.** There is no bound on $n$ or its prime factors in the input. Up to $10^{3000}$ the solutions are $1$, $6$ and $840$. For each positive $d$, only finitely many solutions are not divisible by $d$. **It remains open whether any further solution exists.** See the [Lean proof](projects/cyclic-square-psos/Solution.lean) and the [source audit](projects/cyclic-square-psos/SOURCES.md).

## M0020 · Two intervals covering the poset of subgroup classes

Order the conjugacy classes of subgroups of a finite group by inclusion of representatives. Tărnăuceanu asks which groups have proper nontrivial subgroups $M,N$ such that every subgroup is conjugate into $M$ or contains a conjugate of $N$.

**A finite permutation test characterizes them.** One may take $M$ maximal of prime-power index $p^a$ and $N$ of order $p$ inside any chosen Sylow $p$-subgroup. The test asks that stabilizers of certain sets of cosets fix a coset of $M$. The same stabilizers recover exactly the maximal subgroups containing no conjugate of $N$. See the [Lean proof](projects/two-conjugacy-intervals/Solution.lean) and the [source audit](projects/two-conjugacy-intervals/SOURCES.md).

## M0019 · Posets of subgroup exponents

Group the subgroups of a finite group by exponent, and order the classes by existence of nested representatives. Tărnăuceanu asks when this relation is a partial order and when it is a lattice.

**Both questions have tests on elements.** The relation is a partial order exactly when a one-step test on adjoining an element of prime-power order succeeds. It is a lattice exactly when the realized exponents are closed under gcd and every divisibility among them has nested witnesses. Transitivity is automatic when the exponent has at most four prime factors with multiplicity. A group of exponent $180$ shows that this bound is sharp. See the [Lean proof](projects/exponent-class-posets/Solution.lean) and the [source audit](projects/exponent-class-posets/SOURCES.md).

## M0018 · Breaking points among centralizers of normal subgroups

Tărnăuceanu asks which groups have a breaking point among the centralizers of normal subgroups: one strictly between the center and the group that is comparable with every other such centralizer.

**A test on elements decides the question for every group.** Join $x$ to $y$ when some element commutes with all conjugates of $y$ but not with all conjugates of $x$. A breaking point exists exactly when some noncentral $x$ commutes with all conjugates of everything reachable from it. For finite groups, the multiset of the numbers $d(x)$ of elements commuting with every conjugate of $x$ already determines all the breaking points. See the [Lean proof](projects/normal-centralizer-breaks/Solution.lean) and the [source audit](projects/normal-centralizer-breaks/SOURCES.md).

## M0017 · Orders of proper normal subgroups in arithmetic progression

Tărnăuceanu asks which finite groups have the orders of their proper normal subgroups in arithmetic progression. The trivial subgroup counts when proper, and progressions with one or two terms qualify.

**There are at most three terms.** A nontrivial finite group qualifies exactly when any two distinct intermediate normal subgroups are complementary direct factors, and intermediate orders $a<b$ satisfy $b=2a-1$. So the groups are simple, have a unique intermediate normal subgroup, or are products of two simple groups whose orders are equal or satisfy this relation. See the [Lean proof](projects/normal-order-progressions/Solution.lean) and the [source audit](projects/normal-order-progressions/SOURCES.md).

## M0016 · Characteristic subgroup lattices of direct products

Let $H,K$ be finite groups with no common nontrivial direct factor. Tărnăuceanu asks for the lattice of characteristic subgroups of $H\times K$ and when it is isomorphic to the product of the two characteristic subgroup lattices.

**Two conditions are necessary and sufficient.** Every homomorphism from either factor to the center of the other is trivial, and no nontrivial section fixed by all automorphisms of $H$ is isomorphic to one fixed by all automorphisms of $K$. Any abstract lattice isomorphism already forces the map $(A,B)\mapsto A\times B$ to be one. The paper also describes the whole lattice by Goursat data and block homomorphisms. See the [Lean proof](projects/characteristic-product-lattices/Solution.lean) and the [source audit](projects/characteristic-product-lattices/SOURCES.md).

## M0015 · Prime-power orders with exactly two Chermak–Delgado measures

The Chermak–Delgado measure of a subgroup $H\le G$ is $|H|\,|C_G(H)|$. Tărnăuceanu asks for which primes $p$ and positive integers $n$ some group of order $p^n$ has exactly two values of this measure.

**Exactly when $n$ is odd, for every prime.** For even exponents, take an abelian subgroup maximal subject to missing a central element of order $p$. The quotient of its centralizer has a single subgroup of order $p$, and the two-value condition forces its order to be $p$ or $p^3$. Heisenberg-type groups realize every odd exponent. See the [Lean proof](projects/two-chermak-delgado-measures/Solution.lean) and the [source audit](projects/two-chermak-delgado-measures/SOURCES.md).

## M0014 · Every rational number in (0,1] is a cyclicity degree

The cyclicity degree of a finite group is the proportion of its subgroups that are cyclic. Tărnăuceanu and Tóth ask whether every rational number in $(0,1]$ occurs, and whether the values are dense in $[0,1]$.

**Every rational value occurs.** The groups are semidirect products of cyclic groups, with a second factor of coprime order when needed. Primes in an arithmetic progression make the divisor sum large enough, a lifting argument adjusts the number of divisors, and a last prime comes from Dirichlet's theorem. Density follows from exact attainment. See the [Lean proof](projects/rational-cyclicity-degrees/Solution.lean) and the [source audit](projects/rational-cyclicity-degrees/SOURCES.md).

## M0013 · The smallest nonabelian group with a complete integral

Fasolă and Tărnăuceanu call a finite group $H$ a complete integral of $G$ when $H'\cong G$ and the subgroups of $G$ are, up to isomorphism, exactly the derived subgroups of subgroups of $H$. They ask whether $A_4$ is the smallest nonabelian group with one.

**Yes, and it is the only one of order twelve.** If $H'$ is nonabelian, no subgroup of $H$ has a cyclic derived subgroup of index two in $H'$. This excludes every nonabelian group with a cyclic subgroup of index two, including $Q_8$, with no bound on the order of $H$. All nonabelian groups of order below twelve have such a subgroup. $S_4$ is a complete integral of $A_4$. See the [Lean proof](projects/complete-integrals/Solution.lean) and the [source audit](projects/complete-integrals/SOURCES.md).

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
