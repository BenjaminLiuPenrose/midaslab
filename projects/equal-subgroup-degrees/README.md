# Equal subgroup commutativity degrees below one

**Yes.** For a group of order 96, two uniformly and independently chosen subgroups permute with probability $5/6$. Choosing only cyclic subgroups gives exactly the same probability. The common values strictly below one are dense in $[0,1]$ even for non-nilpotent groups.

[Five-page paper](paper/EqualDegrees.pdf) · [TeX](paper/EqualDegrees.tex) · [Lean theorems](Solution.lean) · [Verification log](Verification.log) · [Sources and prior claims](SOURCES.md)

## Questions

[Tărnăuceanu and Lazorec (2018), Problem 5.4](https://www.math.uaic.ro/~martar/pdf/articole/articol%2084.pdf#page=15) asks whether the two degrees can coincide at a value other than one. [Lazorec, Problems 5.1 and 5.3](https://arxiv.org/pdf/1712.06692#page=10) asks about density for the two degrees separately and repeats the equality question. Our density theorem imposes equality on every approximating group.

The test is equality of the two product sets $HK$ and $KH$. It does not require every element of $H$ to commute with every element of $K$. Both samples include the trivial subgroup. Ordered pairs with repetition have equal weight.

## Construction

Let $p$ be an odd prime and $m\ge2$. Put

$$G_{p,m}=(C_p\rtimes C_{2^m})\times C_4\times C_2,$$

where a generator of $C_{2^m}$ acts by inversion. The two degrees satisfy

$$\operatorname{sd}(G_{p,m})=\operatorname{csd}(G_{p,m})=1-\frac{p(p-1)}{(p+2m-1)^2}.$$

The key is that all nonpermuting pairs come from distinct complements of $C_p$. Each complement has 27 subgroups with nontrivial action, eight of them cyclic. The same fraction $8/27$ of the entire subgroup lattice is cyclic. Restricting both choices therefore scales the failures and all ordered pairs by the same factor.

| Order | Parameters $(p,m)$ | All permuting pairs / all pairs | Cyclic permuting pairs / cyclic pairs | Common value |
|---:|:---:|---:|---:|:---:|
| 96 | (3, 2) | 21,870 / 26,244 | 1,920 / 2,304 | 5/6 |
| 160 | (5, 2) | 32,076 / 46,656 | 2,816 / 4,096 | 11/16 |
| 192 | (3, 3) | 42,282 / 46,656 | 3,712 / 4,096 | 29/32 |

## Lean verification

| Declaration | Statement |
|---|---|
| `Csd.answer` | A finite group with equal degrees different from one exists. |
| `Csd.at96` | The group can have order 96 and both degrees exactly 5/6. |
| `Csd.family` | The formula, group order and non-nilpotence hold for all odd primes and $m=n+2$, $n\in\mathbb N$. |
| `Csd.dense_common` | For each $x\in[0,1]$ and $\varepsilon>0$, some finite non-nilpotent group has equal degrees strictly below one within $\varepsilon$ of $x$. |

[Group](CsdProof/Group.lean) defines the multiplication. [Classify](CsdProof/Classify.lean), [Cyclic](CsdProof/Cyclic.lean) and [Permute](CsdProof/Permute.lean) prove an exhaustive parametrization and the two predicates. [Counts](CsdProof/Counts.lean) checks the base case by a finite certificate. [LayerMaps](CsdProof/LayerMaps.lean) and [Growth](CsdProof/Growth.lean) prove the general counts by induction. [Tally](CsdProof/Tally.lean) counts ordered pairs. [Limit](CsdProof/Limit.lean) bounds the first value and each successive step, giving a direct approximation proof.

Run with Elan, Git and Python 3.10 or newer from this folder. Lean and Mathlib are pinned at v4.36.0.

~~~sh
lake exe cache get
lake build Challenge Solution
lake env python3 checks/verify.py
python3 checks/enumerate.py
~~~

The verifier compiles [independent restatements](checks/endpoints.lean.in), audits 21 declarations and replays all 13 proof modules. Only propositional extensionality, classical choice and quotient soundness are allowed. [Challenge.lean](Challenge.lean) is a separate comparison template with four intentional placeholders. No proof module depends on it. The [Python check](checks/enumerate.py) reconstructs the three examples directly from multiplication tables. Its [output](checks/enumeration.txt) is supplementary.

## Provenance

Earlier formulas already imply density of each degree separately. Two early preprints claimed non-density, and the corresponding journal versions omit those claims. The [source audit](SOURCES.md) and page 4 of the paper explain the difference. We found no earlier proof of dense exact common values in the material searched. Priority remains unconfirmed.

Benjamin Liu directed the research. OpenAI Codex agents developed the argument, formalization and manuscript, checked the sources and independently reviewed the statements. The finite certificate technique adapts [MidasLab M0002](https://github.com/BenjaminLiuPenrose/midaslab/tree/b1c1680c82bc44d9ec145dfaf5f13d3d1d573aec/projects/subgroup-diamonds/DiamondProof). No external peer review is claimed.
