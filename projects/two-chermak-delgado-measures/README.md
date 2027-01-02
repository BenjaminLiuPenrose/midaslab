# Prime-power orders with exactly two Chermak–Delgado measures

The Chermak–Delgado measure of a subgroup $H\le G$ is $|H|\,|C_G(H)|$. Tărnăuceanu asks for which primes $p$ and positive integers $n$ some group of order $p^n$ has exactly two values of this measure.

**Exactly when $n$ is odd, for every prime.** For even exponents, take an abelian subgroup maximal subject to missing a central element of order $p$. The quotient of its centralizer has a single subgroup of order $p$, and the two-value condition forces its order to be $p$ or $p^3$. Heisenberg-type groups realize every odd exponent.

[Paper](paper/TwoMeasures.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Finite groups with a certain number of values of the Chermak–Delgado measure](https://doi.org/10.1142/S0219498820500887). Problem 1, page 2050088-6. Author version https://www.math.uaic.ro/~martar/pdf/articole/articol%20103.pdf#page=6.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `CD`.

1. [`orders`](Solution.lean). Tărnăuceanu (2020), Problem 1. For a prime `p` and positive `n`, some group of order `p^n` has exactly two Chermak–Delgado measures exactly when `n` is odd. The odd exponents were already known.

## Scope and earlier work

The theorem determines the possible orders. It does not classify the groups with exactly two measures.

The source already gives every odd exponent in Corollary 2.3(a) and Theorem 3.3. The contribution here is the exclusion of even exponents. An explicit construction is included for completeness. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 10 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders.

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
