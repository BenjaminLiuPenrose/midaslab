# The smallest nonabelian group with a complete integral

Fasolă and Tărnăuceanu call a finite group $H$ a complete integral of $G$ when $H'\cong G$ and the subgroups of $G$ are, up to isomorphism, exactly the derived subgroups of subgroups of $H$. They ask whether $A_4$ is the smallest nonabelian group with one.

**Yes, and it is the only one of order twelve.** If $H'$ is nonabelian, no subgroup of $H$ has a cyclic derived subgroup of index two in $H'$. This excludes every nonabelian group with a cyclic subgroup of index two, including $Q_8$, with no bound on the order of $H$. All nonabelian groups of order below twelve have such a subgroup. $S_4$ is a complete integral of $A_4$.

[Paper](paper/CompleteIntegral.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Georgiana Fasolă and Marius Tărnăuceanu, [Completely realizable groups](https://doi.org/10.1142/S0219498824501639). Remark on page 6 of the author version, https://www.math.uaic.ro/~martar/pdf/articole/articol%20127.pdf#page=6.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `IntegralTest`.

1. [`sym_complete`](Solution.lean). The symmetric group on four letters is a complete integral of the alternating group.
2. [`lower_bound`](Solution.lean). A finite nonabelian group with a finite complete integral has order at least twelve. There is no bound on the order of the integral.
3. [`smallest`](Solution.lean). The alternating group on four letters is a smallest nonabelian finite group with a complete integral, as conjectured by Fasolă and Tărnăuceanu.
4. [`equality_case`](Solution.lean). At order twelve the alternating group is the only nonabelian example up to isomorphism.

## Scope and earlier work

The source's broader Problem 1, the classification of all completely realizable groups, is not addressed. Commutators are formed inside the ambient group, and the three isomorphism conditions are stated independently as in the source.

The source paper exhibits $S_4$ as an integral of $A_4$ and reports a computer search for $Q_8$ up to order 500. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 6 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders.

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
