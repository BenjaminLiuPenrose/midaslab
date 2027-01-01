# The unique maximum for subgroup factorizations

[Research note](paper/Factorizations.pdf) · [Lean statements and proofs](Solution.lean) · [Source audit](SOURCES.md) · [Search of proof repositories](SEARCH.md)

For a finite group $G$, write $F_2(G)$ for the number of **ordered** pairs of subgroups $H,K$ whose set product $HK$ equals $G$. Either subgroup may be the whole group. The factors may intersect. Together generating $G$ is a weaker condition.

**Theorem.** For every prime $p$ and every group of order $p^n$, the elementary abelian group $V=C_p^n$ satisfies

$$F_2(G)\leq F_2(V),\qquad F_2(G)=F_2(V)\ \Longleftrightarrow\ G\cong V.$$

This proves [Tărnăuceanu’s Conjecture 6, printed p. 6](https://combinatorialpress.com/article/ars/Volume%20128/volume-128-paper-1.pdf#page=4). The author proved the cases through $n=3$. Our proof covers nonabelian groups and all nonnegative $n$. It constructs an injection preserving both subgroup orders, so it also bounds every count with prescribed factor sizes.

## Proof map

1. [Induction](FactorProof/Induction.lean) chooses a central subgroup of order $p$. [Lifts](FactorProof/Lifts.lean) characterizes all factorizations lying over a given pair in the quotient. A subgroup is either a full preimage or the image of a section. When both are section images, their product covers the group exactly when the two sections disagree somewhere on the intersection.
2. [Bounds](FactorProof/Bounds.lean) bounds the number of extensions of each section by the relevant subgroup index. [Linear](FactorProof/Linear.lean) proves exact equality in the vector-space model.
3. [Compare](FactorProof/Compare.lean) uses a common injection for the sections on the intersection, preserving disagreement. [Main](FactorProof/Main.lean) shows that equality forces the central extension to split. [Exact](FactorProof/Exact.lean) identifies the group up to isomorphism.

The paper adds a second, written proof through chains of index-$p$ subgroups. The [companion result](../lex-factorizations) addresses the separate ordering question on the same page of the source.

## Verification and credits

With Git, Elan and Python 3.10 or later, run the following from this project directory.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The solution is self-contained apart from the pinned Lean 4.36.0 and Mathlib dependencies. The verification script checks the three theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`, then runs `leanchecker` on every solution module. The separate [statement template](Challenge.lean) deliberately uses three `sorry` placeholders for [Comparator](comparator.json). It is outside the solution's import graph.

Benjamin Liu directed the research and maintains this project. OpenAI Codex agents developed the proofs, performed the searches and checks, and prepared the manuscript and code. The work has been reviewed by agents. No priority or human peer-review claim is made. Licensed under [Apache 2.0](LICENSE).
