# Relative subgroup commutativity degrees in finite nilpotent groups

**No finite nilpotent group has exactly two relative subgroup commutativity degrees.** This answers [Problem 2.7, p. 163](https://publi.math.unideb.hu/paper/2285/download/10_5486_PMD_2019_8290.pdf#page=7) of Lazorec and Tărnăuceanu (2019), which appears as [Problem 5.2 in the preprint](https://arxiv.org/pdf/1801.09133#page=9). The classification of all finite groups in Problem 2.6 remains outside this result.

[Three-page paper](paper/TwoDegrees.pdf) · [TeX](paper/TwoDegrees.tex) · [Lean theorems](Solution.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md)

## What varies

Fix a finite group $G$. For each subgroup $H$ choose $X$ uniformly among the subgroups of $H$ and independently choose $Y$ uniformly among all subgroups of $G$. Write $s(H)$ for the probability that $XY=YX$ as sets. Both choices include the trivial subgroup. The second sample space stays fixed even when $H$ changes.

For nilpotent $G$, either all the probabilities are one, or at least three different values occur. In the latter case some proper subgroup has probability different from both $1$ and $s(G)$. The order-eight dihedral group attains three values, namely $1$, $9/10$ and $23/25$. The source paper already gives this example in its proof of Corollary 3.2.

## Why two values fail

Suppose the only values are $1$ and $t$. Let $L(H)$ be the subgroups of $H$. For $X\le G$, divide its number of nonpermuting partners in $G$ by $(1-t)|L(G)|$ to obtain $w(X)$. Then

$$
\sum_{X\le H} w(X)=
\begin{cases}
0 & s(H)=1,\\
|L(H)| & s(H)=t.
\end{cases}
$$

Every weight is an integer. Subtract the sum over proper subgroups from the displayed sum and use induction. The weights are constant under conjugation and zero on normal subgroups.

A failure of permutability occurs with some $X$ properly contained in a Sylow $p$-subgroup $P$. Take a maximal subgroup $M$ of $P$ containing $X$. In each of $P$ and $M$ the weight sum equals the number of subgroups. Conjugation by $P$ partitions these sums into orbits. Every fixed subgroup is normal in $G$ by nilpotence, and every other orbit contributes a multiple of $p$. Both subgroup counts are therefore divisible by $p$.

But a group of order $p^n$ has $n+1$ subgroups modulo $p$. The orders of $P$ and $M$ differ by one factor of $p$, so their subgroup counts differ by one modulo $p$. This is the contradiction.

## Lean verification

| Declaration | Content |
|---|---|
| `Rel.answer` | The image of the relative degree function never has cardinality two for a finite nilpotent group. |
| `Rel.pgroup_answer` | The specialization to all finite $p$-groups. |
| `Rel.third_value` | A nonpermuting pair implies a third value at a proper subgroup. |

[Score](RelProof/Score.lean) counts failed pairs, and [Weights](RelProof/Weights.lean) proves integrality. [Primary](RelProof/Primary.lean) locates the Sylow subgroup and proves normality of fixed points. [Orbit](RelProof/Orbit.lean) proves the weighted orbit count. [Card](RelProof/Card.lean) proves the classical congruence by counting homomorphisms. The [main proof](Solution.lean) combines them.

Run in this directory with Elan, Git and Python 3.10 or later. Lean and Mathlib are pinned to v4.36.0.

~~~sh
lake exe cache get
lake build Challenge Solution
lake env python3 checks/verify.py
python3 checks/dihedral.py
~~~

The [independent statement](checks/endpoints.lean.in) takes the first subgroup inside $H$ and maps it into $G$. It proves that this definition agrees with counting ambient subgroups contained in $H$, then rules out the original existential statement. The verification script checks the allowed axioms and replays every proof module. Only propositional extensionality, classical choice and quotient soundness are permitted. [Challenge.lean](Challenge.lean) is an isolated comparison template with three intentional placeholders. The [dihedral computation](checks/dihedral.py) checks the illustration separately.

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, formalization and manuscript, checked the literature and reviewed the argument. Priority and external peer review are unconfirmed.
