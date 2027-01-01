# A gap for relative cyclic subgroup commutativity degrees

**No finite group has exactly two relative cyclic subgroup commutativity degrees.** This proves [Lazorec's Conjecture 3.10, p. 4029](https://www.pmf.ni.ac.rs/filomat-content/2019/33-13/33-13-4-10215.pdf#page=9). The [preprint](https://arxiv.org/pdf/1803.01149v2#page=10) calls it Conjecture 3.11.

[Seven-page paper](paper/CyclicGap.pdf) · [TeX](paper/CyclicGap.tex) · [Lean theorems](Solution.lean) · [Verification log](Verification.log) · [Prior work](SOURCES.md)

## What the theorem says

Fix a finite group $G$. For each subgroup $H$ choose a cyclic subgroup $X$ of $H$ and a cyclic subgroup $Y$ of $G$ independently and uniformly. The trivial subgroup is eligible in both choices. Write $s(H)$ for the probability that $XY=YX$ as sets. The sample space for $Y$ stays fixed as $H$ varies.

If every pair of cyclic subgroups permutes, the probability is always one. Otherwise $s(1)=1$ and $s(G)<1$. We prove that **some proper subgroup** $H$ has a probability different from both of those numbers. This holds even when the group is non-nilpotent.

The source paper constructs groups for every positive image size except two in Corollary 3.4. The theorem settles the remaining case. The separate question about sampling all subgroups of a nilpotent group is treated in [M0010](https://github.com/BenjaminLiuPenrose/midaslab/tree/fb91f8473c91cdbf5aa2798d43a3a4c920b2fd82/projects/nilpotent-relative-degrees).

## How the proof works

Assume the values are $1$ and $t<1$. Give each cyclic subgroup $X$ weight equal to its number of nonpermuting cyclic partners divided by $(1-t)$ times the number of cyclic subgroups of $G$. The total weight inside any subgroup is either zero or its number of cyclic subgroups. Call a cyclic subgroup **good** if its weight is zero. Along a chain of cyclic subgroups of prime-power order, only the largest can have positive weight.

| Step | Obstruction | Lean |
|---|---|---|
| Two values | Permuting with a fixed cyclic subgroup passes down a cyclic prime-power chain. This controls the weights. | [Chain](GapProof/Chain.lean) · [Degrees](GapProof/Degrees.lean) |
| Non-nilpotent groups | Three conjugates of a cyclic complement force a weight deficit too large for a smaller direct product. | [Witness](GapProof/Witness.lean) · [Cross](GapProof/Cross.lean) |
| Reduction to a prime | In a nilpotent group a nonpermuting cyclic pair yields one in a single Sylow subgroup. | [Components](GapProof/Components.lean) |
| Odd primes | Orbit counting forces the cyclic subgroup count to vanish modulo the prime. In a noncyclic Sylow subgroup the residue is two. | [Residue](GapProof/Residue.lean) · [Odd](GapProof/Odd.lean) |
| The prime two | Three index-two subgroups force equality in a cyclic subgroup count. A coset without involutions makes that count strictly smaller. | [Two](GapProof/Two.lean) · [TwoCount](GapProof/TwoCount.lean) |

## Check the proof

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

[Solution.lean](Solution.lean) proves `Gap.answer` and `Gap.third_value`. The [independent check](checks/endpoints.lean.in) counts pairs with the first subgroup in $H$ itself, proves agreement with the ambient representation, and rules out an example. The audit checks the axioms of 91 declarations and replays all 24 solution modules with `leanchecker`. The two placeholders in [Challenge.lean](Challenge.lean) supply the statements for comparison. The solution imports no challenge module.

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean formalization and manuscript. This project adapts the orbit and Sylow arguments from M0010. The literature search has [limitations](SOURCES.md). There has been no external peer review, and priority remains unconfirmed.
