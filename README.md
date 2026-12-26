# Three obstructions for Chebyshev interpolation

This project checks three interpretations of [Erdős problem 1151](https://www.erdosproblems.com/1151)
in Lean 4.36.0. The original wording leaves the role of the evaluation point unclear.
These results explain why the quantifier over the point and the possibility of an
empty target matter in polynomial approximation.

## Statements

Let $f$ be a continuous real function on $[-1,1]$. For each $n\ge 1$, interpolate
$f$ by the polynomial of degree at most $n-1$ at the nodes
$\cos((2k+1)\pi/(2n))$ for $0\le k<n$. Write $C_x(f)$ for the set of finite real
subsequential limits of the values at $x$ as $n$ tends to infinity.

1. **Prescribed point.** The assertion that every closed subset of the interval can
   be realized as $C_x(f)$ for every prescribed $x$ is false, even when $f$ can depend
   on both the point and the target. Take $x=0$ and the empty target. Every odd
   row contains zero and therefore gives $f(0)$.
2. **Domain of finite clustering.** For any $f$, if the set of $x$ in the interval
   with nonempty $C_x(f)$ is closed, it equals the whole interval.
3. **One function for every point.** No single $f$ has $C_x(f)=\{-1,1\}$ at all
   points of the interval.

These are the counterexample implied by Lemma 6.3, the closed-domain conclusion
of Theorem 7.1 and Proposition 7.2 of [Chojecki's note](https://www.ulam.ai/research/erdos1151.pdf).
We do not prove the full fixed-point classification, the realization of every
nonempty closed target, the historical assertion at odd-denominator points,
or a general divergence theorem.

## Proof idea

A node in row $n$ occurs in every row $(2m+1)n$, so its function value belongs to
its cluster set. These nodes are dense. For $x=\cos(\pi a)$ with $0\le a\le1$,
take index $\lfloor an\rfloor$ in row $n+1$. The node angles tend to $\pi a$,
including at the endpoints. The second claim follows by closedness. For the
third, continuity forces the image of $f$ into the two-point set. A connected
image in this set is a singleton. Constant functions have constant interpolants,
which rules out two distinct cluster values.

## Provenance

This is a standalone adaptation of the three inline proofs from
[Formal Conjectures PR 12001](https://github.com/google-deepmind/formal-conjectures/blob/92094f892f6820be1eb00b32c4be5e4715e03464/FormalConjectures/ErdosProblems/1151.lean).
The definitions follow the conventions in [Allen Hart's PR 3978](https://github.com/google-deepmind/formal-conjectures/pull/3978).
[Nicolas Fernando Martini's earlier Lean development](https://github.com/rolottr/erdos-1151-cluster-sets/tree/4d949636cb15c36f37688591bac86b4036d538cc)
proves all three conclusions as part of a broader classification. The proofs here
were developed independently of Martini's Lean proofs and subsequently compared
with them. They use density of recurring nodes directly and need no classification
of exceptional points. We claim no priority for the results.

Benjamin Liu directed the project and is responsible for maintenance. OpenAI
Codex wrote the Lean proofs and prepared the checks and documentation. There is
no claim of independent human review. The code is licensed under Apache-2.0.

## Verification

Run `lake exe cache get` and `lake build`. The only placeholders are the three
intended Challenge statements. Solution proves each using Mathlib. The two
modules declare the same names and must be checked separately. The pinned
Palomar workflow runs Comparator with `comparator.json`. The permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`.
