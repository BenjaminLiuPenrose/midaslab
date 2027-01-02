# Counting covers of finite Hamiltonian groups by proper subgroups

Tărnăuceanu asks for the number of ways to write a finite Hamiltonian group as a union of $r$ proper subgroups, for arbitrary $r\ge 3$. Covers are unordered sets of distinct subgroups, and redundant members are allowed.

**For each $r$, a fixed finite table gives the count for all such groups.** The input consists of the cyclic factors, the group order and the number of subgroups. A first reduction bounds the exponent of each cyclic $p$-factor by $\lfloor (r-2)/(p-1)\rfloor$. The second formula counts families by their members of small index.

[Paper](paper/HamiltonianCovers.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Some combinatorial aspects of finite Hamiltonian groups](https://bims.iranjournals.ir/article_446.html). Problem 1, page 852. Author version https://www.math.uaic.ro/~martar/pdf/articole/articol%2053.pdf#page=12.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `SubCovers`.

1. [`original`](Solution.lean). Tărnăuceanu (2013), Problem 1. For every finite group with all subgroups normal, in particular every finite Hamiltonian group, the number of covers by `r` proper subgroups is given by the finite table for `r` and the number of proper subgroups.
2. [`power_formula`](Solution.lean). The count reduces to the quotient by `forced G r`, whose cyclic factors have exponents bounded in terms of `r`.
3. [`compressed`](Solution.lean). The count computed on a quotient `Q` from a decomposition of `Q` into a base group and cyclic factors. The kernel must lie in `forced G r`.

## Scope and earlier work

The table is finite and depends only on $r$, but it is extremely large. The result is structural and not intended for computation at large $r$. Related general facts on covers may give a shorter route to a signed bounded-quotient formula, as discussed in the source audit. Known formulas for the total number of subgroups are cited and not formalized.

The index bound for covers and the power bound are close to results of Tomkinson, [Lettl and Sun](https://arxiv.org/abs/math/0411144) and [Sambale](https://arxiv.org/pdf/2609.09052#page=2). The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 14 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/test.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
