# Every rational number in (0,1] is a cyclicity degree

The cyclicity degree of a finite group is the proportion of its subgroups that are cyclic. Tărnăuceanu and Tóth ask whether every rational number in $(0,1]$ occurs, and whether the values are dense in $[0,1]$.

**Every rational value occurs.** The groups are semidirect products of cyclic groups, with a second factor of coprime order when needed. Primes in an arithmetic progression make the divisor sum large enough, a lifting argument adjusts the number of divisors, and a last prime comes from Dirichlet's theorem. Density follows from exact attainment.

[Paper](paper/RationalCyclicity.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu and László Tóth, [Cyclicity degrees of finite groups](https://doi.org/10.1007/s10474-015-0480-2). Section 5, page 503. Author version https://www.math.uaic.ro/~martar/pdf/articole/articol%2072.pdf#page=15.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `CycReal`.

1. [`fraction`](Solution.lean). Every reduced fraction strictly between zero and one is the cyclicity degree of a finite group, stated by cross multiplication.
2. [`rational`](Solution.lean). Tărnăuceanu and Tóth (2015), Section 5. Every rational number in `(0,1]` is the cyclicity degree of a finite group.
3. [`density`](Solution.lean). Every point of the unit interval is a limit of cyclicity degrees. This was known before and follows here from exact attainment.

## Scope and earlier work

Density is included as a consequence and is not new. The proof uses the prime number theorem in arithmetic progressions and Dirichlet's theorem from Mathlib and its dependencies.

Density was proved earlier, for example in [Lazorec, Corollary 3.3](https://arxiv.org/pdf/2405.04141#page=11). The subgroup count for these semidirect products specializes Theorem 3.4.1 of the source. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 9 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/examples.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
