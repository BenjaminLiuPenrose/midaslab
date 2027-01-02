# Cyclic subgroup commutativity degrees of metacyclic groups

The cyclic subgroup commutativity degree is the probability that two uniformly chosen cyclic subgroups permute. Tărnăuceanu and Lazorec ask for an explicit computation for ZM-groups or, more generally, arbitrary finite metacyclic groups.

**A weighted double sum evaluates it in general.** For a cyclic normal subgroup of order $m$ with cyclic quotient of order $n$, each sum has $m\tau(n)$ rows. Each pair of rows is tested using a commutator and a few powers and element orders. Nonsplit extensions are included, and no subgroup enumeration is needed.

[Paper](paper/MetacyclicDegrees.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu and Mihai-Silviu Lazorec, [Cyclic subgroup commutativity degrees of finite groups](https://doi.org/10.4171/RSMUP/139-9). Problem 5.1, page 239, https://ems.press/content/serial-article-files/43970#page=15.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `MetaCsd`.

1. [`formula`](Solution.lean). The cyclic subgroup commutativity degree of a finite group mapping to a cyclic group with cyclic kernel, where `c` generates the target. The evaluation uses only rows and the power test.
2. [`metacyclic`](Solution.lean). Tărnăuceanu and Lazorec (2018), Problem 5.1, for an arbitrary finite metacyclic group. For every cyclic normal subgroup `N` with cyclic quotient, the degree equals the explicit sum for a generator of the quotient.

## Scope and earlier work

The formula is a finite sum with an explicit test, not a closed product formula. The count $m\tau(n)$, the coordinate arithmetic and the worked inversion example are explained in the paper. The formal statement uses the group operations.

Lazorec gives a [formula for ZM-groups](https://arxiv.org/pdf/1712.06692#page=7). Subgroup descriptions by [Yang](https://link.springer.com/article/10.1007/s11401-020-0197-6) and [Jimenez Ramos](https://arxiv.org/pdf/2610.15777#page=9) would also allow direct enumeration. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 13 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/examples.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
