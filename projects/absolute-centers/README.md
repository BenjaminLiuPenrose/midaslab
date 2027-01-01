# Complete realization of finite abelian groups as absolute centers

**Every finite abelian group is completely $L$-realisable.** This answers the conjecture of Georgiana Fasolă and Marius Tărnăuceanu in [*Communications in Algebra* 52 (2024), p. 1827](https://www.math.uaic.ro/~martar/pdf/articole/articol%20134.pdf#page=3).

[Six-page research note](paper/AbsoluteCenters.pdf) · [Lean proof](Solution.lean) · [Verification log](Verification.log) · [Dated source search](SOURCES.md)

## What the proof establishes

The absolute center $L(K)$ is the subgroup of elements fixed by every automorphism of $K$. For each finite abelian group $A$, the theorem gives **one finite group $H$** with all of the following properties.

1. $L(H)$ is isomorphic to $A$.
2. Every subgroup of $A$ occurs, up to isomorphism, as $L(K)$ for some subgroup $K$ of $H$.
3. Every subgroup $K$ of $H$ has $L(K)$ isomorphic to a subgroup of $A$.

For each $K$, the automorphisms in the definition are those of $K$ itself. The [definitions](ACProof/Base.lean) and [separate restatement](checks/endpoints.lean.in) make the quantifiers explicit. The latter also reverses the last isomorphism to match the order printed in the paper.

## Main idea

Write $n=|A|$. Replace each cyclic factor of order $r$ by one of order $nr$ to obtain an abelian group $B$. Reduction defines a surjection $f:B\to A$ such that $f(b)=1$ exactly when $b^n=1$. In particular, for every $C\le B$ the map $c^n\mapsto f(c)$ identifies $C^n$ with $f(C)$.

Let $A$ act faithfully on a cyclic group $N$ of odd squarefree order coprime to $|B|$. The witness is $N\rtimes B$, with $B$ acting through $f$. Automorphisms of the full preimage of $C$ must preserve the action on $N$, so the required powers are fixed. For an arbitrary subgroup, a [central automorphism argument](ACProof/Shear.lean) bounds how many elements can be fixed. The [exceptional case](ACProof/Exception.lean) allows at most one extra involution, which can be embedded in $A$.

The [main Lean file](Solution.lean) proves both the original assertion in `AC.answer` and the stronger claim about the form of $H$ in `AC.semidirect_answer`. The illustrative example on page 6 of the note is a separate calculation.

## Reproduce

From this directory, use Elan, Git and Python 3.10 or newer. The toolchain and manifest pin Lean and mathlib v4.36.0.

~~~sh
lake exe cache get
lake build Challenge Solution
lake env python3 checks/verify.py
~~~

The [verifier](checks/verify.py) checks a direct restatement, audits the axioms of 19 declarations and replays 14 modules with Lean's kernel checker. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

[Challenge.lean](Challenge.lean) gives independent comparison statements. Its two placeholders belong only to the test template. The proof modules import no part of that template.

## Provenance and scope

Benjamin Liu directed the research. OpenAI Codex agents developed the construction, proofs, manuscript and Lean formalization. A separate agent compared the statement against the published conjecture. No external peer review is claimed.

[Brescia's introduction](https://www.iris.unina.it/retrieve/d395fb98-c6c0-485d-b71f-3a510352252f/amc_3554.pdf#page=2) reports a prior result on realizing a finite abelian group as an absolute center. It does not state the two subgroup conditions. The cited preprint was unavailable in the searches recorded on 1 January 2027. The full conjecture is proved here, and priority remains unconfirmed.
