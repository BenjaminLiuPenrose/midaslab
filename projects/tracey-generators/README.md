# Tracey's generator bound

[Tracey's Theorem 1.1](https://arxiv.org/pdf/1506.04256#page=1) bounds the number of generators of a minimally transitive permutation group of degree $n$ by $1+\max_{p\mid n}v_p(n)$, with maximum zero for $n=1$. The general theorem is a [published result](https://doi.org/10.1016/j.jalgebra.2016.04.021). **The Lean formalization is partial.**

- [Four-page proof and dependency audit](paper/Tracey.pdf) and [TeX source](paper/Tracey.tex)
- [Public statements](Solution.lean), [endpoint checks](checks/endpoints.lean.in) and [verification transcript](checks/verification.txt)
- [Exact four external propositions and reduction](Overgroups/ReductionToCrowns.lean) together with [the cohomology statement](Overgroups/Cohomology.lean)

## Results

| Declaration in TraceyGenerators | Scope |
| --- | --- |
| `solvable_rank` | Unconditional for solvable minimally transitive permutation groups of any positive degree |
| `prime_power_rank` | Unconditional for minimally transitive groups of degree $p^a$ |
| `rank_of_crowns` | General statement conditional on four finite-group inputs |
| `conditional_h1` | Alternative reduction to a cohomology estimate and a residual generation problem |

The first two proofs generate the permutation group itself. In particular they require no access to generators of a stabilizer. The independent test expands the minimal-transitivity predicate into transitivity and intransitivity of every proper subgroup. The [solvable proof](Overgroups/Permutation.lean) counts complements over a minimal normal subgroup. In [prime-power degree](Overgroups/PrimePower.lean) a transitive Sylow subgroup must be the entire group.

This project extends the earlier Intervals33 development. It retains the `IntervalBounds` endpoints and their dependencies. The stronger interval bound for arbitrary groups continues to need an external theorem. The unconditionally verified cases of Tracey do not remove this dependency.

## Remaining inputs

All four appear as explicit arguments to a Lean theorem. Their proofs have not been supplied to the Lean kernel.

1. `FaithfulH1Bound` is the [Aschbacher–Guralnick cohomology estimate](https://doi.org/10.1016/0021-8693(84)90183-2). Lean gives the passage from [1-cocycles to complement classes](Overgroups/Cohomology.lean).
2. `CriticalCrowns` gives the [Dalla Volta–Lucchini structure](https://doi.org/10.1017/S1446788700001312) of a group requiring more generators than its proper quotients, restricted here to the absence of nontrivial abelian normal subgroups.
3. `SimpleSizes` requires order at least 60 and $|\mathrm{Out}(S)|^3\le |S|$ for nonabelian finite simple groups. [Cossey and Nguyen, p. 190](https://www.math.uakron.edu/~hungnguyen/papers/paper-18.pdf#page=6) give an estimate with exponent 0.259.
4. `CrownGeneration` combines the sufficient direction of the crown generation criterion, the [Detomi–Lucchini probability bound](https://doi.org/10.1112/jlms/jds076) and the automorphism estimate in Tracey's Lemma 4.2. See page 4 of the note.

## Simplification and source check

Checked on 1 January 2027 against the preprint, [accepted manuscript](https://pure-oai.bham.ac.uk/ws/portalfiles/portal/147250649/mintransgens.pdf) and sources linked above. No complete Lean proof surfaced in the public searches. Private developments, differently named results and unindexed repositories may be missing.

The [coordinate argument](Overgroups/Crown.lean) and [valuation count](Overgroups/PrimeBudget.lean) give $k\le 1+ b\,\omega(|S|)$ for a crown of length $k$ and prime exponents bounded by $b$. This avoids the classification of subgroup indices in Tracey's Lemma 3.1. The [numerical proof](Overgroups/Numerical.lean) uses the cube bound. The fourth-root statement in Lemma 4.3 of the accepted manuscript has an exception at [PSL₃(4)](https://brauer.maths.qmul.ac.uk/Atlas/lin/L34/L34d1.html), where $12^4=20736>20160$. These group orders are external data. The calculation concerns the auxiliary estimate and leaves the published generator bound intact.

## Reproduce

The repository uses `Challenge.lean` as a separate comparison template. Its two intentional placeholders are excluded from the solution and verification transcript. The [comparator configuration](comparator.json) lists the two unconditional statements.

Use elan, the included Lean 4.36.0 toolchain, pinned Mathlib v4.36.0 manifest and Python 3.

```sh
lake exe cache get
lake build Challenge Solution
lake env python3 checks/verify.py
```

The script checks independently restated endpoints, audits 23 declarations and replays all 28 project modules. Only propositional extensionality, classical choice and quotient soundness occur as axioms. The four unproved inputs are ordinary hypotheses and remain visible in the printed types.

MidasLab research draft. Benjamin Liu directed the research. OpenAI Codex agents developed the formalization and proof notes. No external peer review or priority claim is implied.
