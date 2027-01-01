# Minimum cyclicity degree of finite p-groups

**Complete Lean proof.** Fix any prime $p$ and $n\ge 0$. Among all groups of order $p^n$, the unique minimizer of the fraction of subgroups that are cyclic is $(C_p)^n$, up to isomorphism. The trivial subgroup is included in both counts.

- [Four-page proof](paper/Cyclicity.pdf) and [TeX source](paper/Cyclicity.tex)
- [Public theorem statements](Solution.lean), [independent restatement](checks/endpoints.lean.in) and [verification transcript](checks/verification.txt)
- [Source history, priority search and mathematical checks](SOURCES.md)

## Scope and status

The abelian case answers [Tărnăuceanu and Tóth, Conjecture 4.0.5(b), version 1](https://arxiv.org/pdf/1406.6899v1#page=18) and [Tărnăuceanu, Conjecture 37(b)](https://www.math.uaic.ro/~martar/pdf/teza%20abilitare/teza%20abilitare.pdf#page=125).
The conclusion for arbitrary finite $p$-groups extends the named question. The conjecture was omitted from the revised preprint and the journal article. No earlier proof was found in the sources reviewed on 1 January 2027. Priority remains unverified. This is a research draft with no claim of peer review or registration.

## The key comparison

Let $S_k(G)$ count subgroups of order $p^k$, let $c(G)$ count nontrivial cyclic subgroups, and set $E=(C_p)^n$. The proof establishes
$$
 S_k(G)c(E)\le S_k(E)c(G) \qquad (1\le k<n).
$$
Count pairs $(H,x)$ with $|H|=p^k$ and $1\ne x\in H$. Grouping the pairs by $\langle x\rangle$ pairs the generator weight of a cyclic subgroup with the number of its overgroups. The weight grows by a factor of $p$ at each step. The upper bound for the overgroup count falls by at least that factor. The strict inequality for nonabelian groups of exponent $p$ uses the fact that every index-$p$ subgroup contains a fixed subgroup of order $p$ in the commutator subgroup. The argument uses elementary group theory and incidence counting.

## Formal map

| File in CyclicProof | Main content |
| --- | --- |
| [Base](CyclicProof/Base.lean) | Model, counted sets and exponent predicate |
| [Interval](CyclicProof/Interval.lean) | Overgroup counts with prescribed lower endpoint |
| [Incidence](CyclicProof/Incidence.lean) | Counting elements using the cyclic subgroup they generate |
| [Elementary](CyclicProof/Elementary.lean) | Exponent, vector-space model and strictness for nonabelian groups |
| [Counts](CyclicProof/Counts.lean) | Cyclic counts, isomorphism and small orders |
| [Layers](CyclicProof/Layers.lean) | Partition of the subgroup lattice by order |
| [Comparison](CyclicProof/Comparison.lean) | Weighted layer inequality |
| [Extremal](CyclicProof/Extremal.lean) | Cross multiplication and equality characterization |

The rational-number endpoints in `Solution.lean` are `CyclicProof.minimum` and `CyclicProof.conjecture_4_0_5_b`. Both apply uniformly to all finite groups of the indicated type in Lean universe zero.

## Reproduce

The repository uses `Challenge.lean` as a separate comparison template. Its two intentional placeholders are excluded from the solution and verification transcript. The [comparator configuration](comparator.json) lists the two unconditional statements.

Install Lean via elan and use the included toolchain and manifest. The first command fetches dependencies and prebuilt Mathlib artifacts for a clean checkout.

```sh
lake exe cache get
lake build Challenge Solution
lake env python3 checks/verify.py
```

The project pins Lean and Mathlib v4.36.0. The script checks an independent statement, audits 13 declarations for axiom dependencies and replays all 9 project modules using leanchecker. Only propositional extensionality, classical choice and quotient soundness occur. The verifier uses the Python standard library.

MidasLab research draft. Benjamin Liu directed the research. OpenAI Codex agents developed the proof, wrote the formalization and cross-checked the result.
