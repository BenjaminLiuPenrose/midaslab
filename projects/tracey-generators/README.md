# Tracey's generator bound and subgroup intervals

Lean proves two cases of Tracey's generator theorem and four results on the number of subgroups containing a given subgroup. The general interval estimate has a written proof using Tracey's published theorem. Both general results still have explicit hypotheses in Lean.

- [Tracey's generator bound in Lean](paper/Tracey.pdf) and [TeX source](paper/Tracey.tex)
- [Prime exponents in subgroup intervals](paper/Intervals.pdf), [TeX source](paper/Intervals.tex) and [interval source audit](INTERVAL_SOURCES.md)
- [Public statements](Solution.lean), [endpoint checks](checks/endpoints.lean.in) and [verification transcript](checks/verification.txt)
- [Exact four external propositions and reduction](Overgroups/ReductionToCrowns.lean) together with [the cohomology statement](Overgroups/Cohomology.lean)

## Generator bounds

[Tracey's Theorem 1.1](https://arxiv.org/pdf/1506.04256#page=1) bounds the number of generators of a minimally transitive permutation group of degree $n$ by $1+\max_{p\mid n}v_p(n)$, with maximum zero for $n=1$. The general theorem is a [published result](https://doi.org/10.1016/j.jalgebra.2016.04.021). **The Lean formalization is partial.**

| Declaration in TraceyGenerators | Scope |
| --- | --- |
| `solvable_rank` | Unconditional for solvable minimally transitive permutation groups of any positive degree |
| `prime_power_rank` | Unconditional for minimally transitive groups of degree $p^a$ |
| `rank_of_crowns` | General statement conditional on four finite-group inputs |
| `conditional_h1` | Alternative reduction to a cohomology estimate and a residual generation problem |

The first two proofs generate the permutation group itself. In particular they require no access to generators of a stabilizer. The independent test expands the minimal-transitivity predicate into transitivity and intransitivity of every proper subgroup. The [solvable proof](Overgroups/Permutation.lean) counts complements over a minimal normal subgroup. In [prime-power degree](Overgroups/PrimePower.lean) a transitive Sylow subgroup must be the entire group.

## Subgroup intervals

Let $G$ be a finite group, $H$ any subgroup, $n=[G:H]$ and $I$ the number of subgroups $K$ with $H\le K\le G$. Both endpoints count, and $H$ may be nonnormal. Write $\Omega(n)$ for the total number of prime factors of $n$ with multiplicity.

The [interval paper](paper/Intervals.pdf) proves $I^4\le n^{\Omega(n)+13}$ using [Tracey's Theorem 1.1](https://doi.org/10.1016/j.jalgebra.2016.04.021). The coefficient $1/4$ of $\Omega(n)$ in the exponent of the bound for $I$ is optimal. The additive constant $13/4$ may admit improvement.

[Palcoux and Spiga, page 2](https://arxiv.org/pdf/2609.10343#page=2) distinguish this quarter coefficient from the exponent in [Guerra, Mastrogiacomo and Spiga, Conjecture 1.3, preprint page 2](https://arxiv.org/pdf/2505.00413#page=2). The displayed preprint inequality follows by adjoining at most $\Omega(n)$ elements to $H$ and recording their cosets. The [source audit](INTERVAL_SOURCES.md) details the two formulations and earlier work. This Lean development is independent of [Palcoux and Spiga’s logarithmic estimate](https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/tree/c123c090302b21441673bd8664ce91b4cf416937) and [ddanila’s work on a stronger comparison problem](https://github.com/ddanila/lefttosolve/tree/9ecc2e0e0883b36ceca9baa4bdff04542c1e5f60/problems/mo-242299).

| Declaration in IntervalBounds | Scope |
| --- | --- |
| `printed` | $I\le n^{\Omega(n)}$ for every finite group |
| `solvable` | $I^4\le n^{\Omega(n)+13}$ for every solvable group |
| `four_primes` | The same bound for any finite group if at most four distinct primes divide $n$ |
| `sharp_examples` | $I^4\ge n^{\Omega(n)}$ for the trivial subgroup of an elementary abelian group of order $2^{2m}$ for every $m$ |
| `general_of_tracey` | The quarter bound in general, assuming [Overgroups.Tracey](Overgroups/Generators.lean) |

The first four statements are unconditional. The [threshold argument](Overgroups/Threshold.lean) records Sylow subgroups at primes whose exponents exceed a threshold $t$. The remaining relative index has every prime exponent at most $t$. For $t=0$ no more generators are needed. For $t=1,2,3$ Tracey's bound supplies $t+1$ generators. Averaging the four costs yields the claimed exponent. A [direct induction](Overgroups/Solvable.lean) supplies the relative generators for solvable groups independently.

## Remaining inputs for Tracey's theorem

All four appear as explicit arguments to a Lean theorem. Their proofs have not been supplied to the Lean kernel.

1. `FaithfulH1Bound` is the [Aschbacher–Guralnick cohomology estimate](https://doi.org/10.1016/0021-8693(84)90183-2). Lean gives the passage from [1-cocycles to complement classes](Overgroups/Cohomology.lean).
2. `CriticalCrowns` gives the [Dalla Volta–Lucchini structure](https://doi.org/10.1017/S1446788700001312) of a group requiring more generators than its proper quotients, restricted here to the absence of nontrivial abelian normal subgroups.
3. `SimpleSizes` requires order at least 60 and $|\mathrm{Out}(S)|^3\le |S|$ for nonabelian finite simple groups. [Cossey and Nguyen, p. 190](https://www.math.uakron.edu/~hungnguyen/papers/paper-18.pdf#page=6) give an estimate with exponent 0.259.
4. `CrownGeneration` combines the sufficient direction of the crown generation criterion, the [Detomi–Lucchini probability bound](https://doi.org/10.1112/jlms/jds076) and the automorphism estimate in Tracey's Lemma 4.2. See page 4 of the note.

## Simplification and source check for Tracey's theorem

Checked on 1 January 2027 against the preprint, [accepted manuscript](https://pure-oai.bham.ac.uk/ws/portalfiles/portal/147250649/mintransgens.pdf) and sources linked above. No complete Lean proof surfaced in the public searches. Private developments, differently named results and unindexed repositories may be missing.

The [coordinate argument](Overgroups/Crown.lean) and [valuation count](Overgroups/PrimeBudget.lean) give $k\le 1+ b\,\omega(|S|)$ for a crown of length $k$ and prime exponents bounded by $b$. This avoids the classification of subgroup indices in Tracey's Lemma 3.1. The [numerical proof](Overgroups/Numerical.lean) uses the cube bound. The fourth-root statement in Lemma 4.3 of the accepted manuscript has an exception at [PSL₃(4)](https://brauer.maths.qmul.ac.uk/Atlas/lin/L34/L34d1.html), where $12^4=20736>20160$. These group orders are external data. The calculation concerns the auxiliary estimate and leaves the published generator bound intact.

## Reproduce

The independent [comparison template](Challenge.lean) has six intentional placeholders. The solution imports none of them. The [comparator configuration](comparator.json) lists the two unconditional generator bounds and the four unconditional interval results. The general conditional statements are excluded from comparison.

Use elan, the included Lean 4.36.0 toolchain, pinned Mathlib v4.36.0 manifest and Python 3.

```sh
lake exe cache get
lake build Challenge Solution
lake env python3 checks/verify.py
```

The script checks independently restated endpoints, audits 28 declarations and replays all 28 project modules. Only propositional extensionality, classical choice and quotient soundness occur as axioms. The transcript shows the four external inputs to `TraceyGenerators.rank_of_crowns` and the assumption of Tracey's theorem in `IntervalBounds.general_of_tracey`.

MidasLab research draft, released under the [Apache License 2.0](LICENSE). Benjamin Liu directed the research. OpenAI Codex agents developed the formalization and proof notes. No external peer review or priority claim is implied.
