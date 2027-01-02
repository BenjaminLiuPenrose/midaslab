# Posets of subgroup exponents

Group the subgroups of a finite group by exponent, and order the classes by existence of nested representatives. Tărnăuceanu asks when this relation is a partial order and when it is a lattice.

**Both questions have tests on elements.** The relation is a partial order exactly when a one-step test on adjoining an element of prime-power order succeeds. It is a lattice exactly when the realized exponents are closed under gcd and every divisibility among them has nested witnesses. Transitivity is automatic when the exponent has at most four prime factors with multiplicity. A group of exponent $180$ shows that this bound is sharp.

[Paper](paper/ExponentPosets.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Remarks on the exponent function associated to a finite group](https://pubs.ub.ro/uploads/articole/4070/SSRSMI20140124V24S01A0013.pdf#page=6). Problem 2, pages 146–147, Sci. Stud. Res. Ser. Math. Inform. 24 (2014).

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `ExpClasses`.

1. [`classification`](Solution.lean). Tărnăuceanu (2014), Problem 2, for every finite group. The relation is a partial order exactly under the one-step element test. It is a lattice exactly when divisibility always has nested witnesses and the realized exponents are closed under greatest common divisors. Existence of all meets is already equivalent to being a lattice.
2. [`sharp_bound`](Solution.lean). The relation is a partial order whenever the exponent has at most four prime factors counted with multiplicity. The bound is sharp: some finite group whose exponent has five prime factors fails.

## Scope and earlier work

The characterization is a test on group elements. It is not a list of isomorphism types. Problem 1 of the source, on surjectivity, is separate. Nothing is claimed about the least order of a counterexample.

Realizing an exponent by elements of prime-power order is standard and appears in [Detomi, Lucchini and Roney-Dougal](https://arxiv.org/pdf/1410.7569#page=2). The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 13 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders.

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
