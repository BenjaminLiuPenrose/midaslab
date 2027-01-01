# Perfect totient groups of non-perfect totient order

**Yes.** There is a finite noncyclic perfect totient group whose order fails the perfect totient number condition. This answers the question following Proposition 6 in [Marius Tărnăuceanu's 2025 article, p. 68](https://pubs.ub.ro/uploads/articole/5962/1771576782_0582434323e658c1c734.pdf#page=4).

[Read the six-page paper](paper/PerfectTotient.pdf) · [Lean theorems](Solution.lean) · [Verification transcript](Verification.log) · [Source and priority check](SOURCES.md)

Write $T(u)$ for the sum starting at $u$ and iterating Euler's totient through the first $1$ inclusive. Let $n$ be the group order, $e$ its exponent and $m$ the number of elements of order $e$. The question asks for $T(m)=n$ and $T(\varphi(n))\ne n$ simultaneously.

| Group | $n$ | $e$ | $m$ | $T(m)$ | $\varphi(n)$ | $T(\varphi(n))$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $(C_3\wr C_3)\times C_9\times C_{11}$ | 8019 | 99 | 5940 | 8019 | 4860 | 6811 |
| $H\times C_{399}$ | 22743 | 399 | 16632 | 22743 | 12312 | 18151 |
| $C_3^2\times C_{38855}$ | 349695 | 116565 | 235008 | 349695 | 176256 | 260223 |

Here $C_j$ is cyclic of order $j$. The wreath product uses the cyclic permutation of three coordinates. The group $H$ consists of the maps $x\mapsto a+7^b x$ on $\mathbb F_{19}$ with $a\in\mathbb F_{19}$ and $b\in\{0,1,2\}$.

## Scope of verification

* **Lean** proves the original existence statement, all three examples and the additional scaling inequality with its equality condition. [The direct restatements](checks/endpoints.lean.in) spell out the first occurrence of 1 and the sum without using the project's definitions of the two conditions. The proof of existence is independent of the searches.
* **Written proofs with finite computations** establish that 8019 is the least order and that the abelian example is unique up to isomorphism at the least abelian order 349695. See the [paper](paper/PerfectTotient.pdf) and the [expanded arguments](Minimum.md), which include alternative exclusions for orders 1323 and 3375. These lower bounds and uniqueness remain outside Lean.

The [comparison statements](Challenge.lean) cover the original question and the abelian and nonabelian nilpotent existence theorems. Their three deliberate placeholders are confined to the statement template. The [solution](Solution.lean) is independent of this template. The affine example and scaling results are additional Lean theorems outside the [comparison list](comparator.json).

## Reproduce the checks

Use Lean and mathlib v4.36.0 with the supplied toolchain and manifest. From this directory, with Elan and Python 3.10 or newer installed, run

~~~sh
lake exe cache get
lake build Challenge Solution
lake env python3 checks/verify.py
~~~

The [verifier](checks/verify.py) compiles the direct restatements, checks 23 declarations for axiom dependencies and replays all 16 project modules with Lean's kernel checker. Only Lean's standard propositional extensionality, classical choice and quotient soundness axioms are allowed.

Run the three separate integer computations with standard Python and assertions enabled.

~~~sh
python3 checks/screen.py
python3 checks/abelian.py
python3 checks/all_types.py
~~~

The [recorded output](checks/arithmetic.txt) gives nine candidate rows below 8019 and the single abelian example through 349695. The last script checks all 796417 abelian isomorphism types in that range whose orders fail the integer condition. The paper rules out the nine rows by group theory.

## Provenance

MidasLab M0007, released under [Apache 2.0](LICENSE) on 1 January 2027. Benjamin Liu directed the research. OpenAI Codex agents developed the examples, proofs, formalization, computational checks and draft, including a separate agent review. The [dated search](SOURCES.md) found no earlier solution in the sources checked. Priority remains unconfirmed. The accompanying research draft has not undergone external peer review.
