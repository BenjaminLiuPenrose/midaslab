# Characteristic subgroup lattices of direct products

Let $H,K$ be finite groups with no common nontrivial direct factor. Tărnăuceanu asks for the lattice of characteristic subgroups of $H\times K$ and when it is isomorphic to the product of the two characteristic subgroup lattices.

**Two conditions are necessary and sufficient.** Every homomorphism from either factor to the center of the other is trivial, and no nontrivial section fixed by all automorphisms of $H$ is isomorphic to one fixed by all automorphisms of $K$. Any abstract lattice isomorphism already forces the map $(A,B)\mapsto A\times B$ to be one. The paper also describes the whole lattice by Goursat data and block homomorphisms.

[Paper](paper/CharacteristicProducts.pdf) · [Lean theorems](Solution.lean) · [Statements](Challenge.lean) · [Verification log](Verification.log) · [Prior work and search limits](SOURCES.md) · [Metadata](formalization.yaml)

The question comes from Marius Tărnăuceanu, [Some combinatorial aspects of finite Hamiltonian groups](https://bims.iranjournals.ir/article_446.html). Problem 4, page 853. Author version https://www.math.uaic.ro/~martar/pdf/articole/articol%2053.pdf#page=13.

## Verified statements

The [comparator](comparator.json) selects these theorems in the namespace `CharProd`.

1. [`isomorphism`](ProductProof/Fixed.lean). For arbitrary finite factors, the characteristic subgroup lattice of `H × K` is abstractly isomorphic to the product of the two lattices exactly when automorphisms have no off-diagonal part and there is no common nontrivial fixed section.
2. [`factor_test`](Solution.lean). Without a common nontrivial direct factor, all automorphisms of `H × K` are diagonal exactly when there are no nontrivial homomorphisms from either factor to the center of the other.
3. [`product_lattice`](Solution.lean). Tărnăuceanu (2013), Problem 4. If the finite groups `H` and `K` have no common nontrivial direct factor, their product has a characteristic subgroup lattice abstractly isomorphic to the product of the two lattices exactly when central homomorphisms in both directions are trivial and there is no common nontrivial fixed section.

## Scope and earlier work

The compared theorems cover the isomorphism criterion. The description of the full lattice by Goursat data is proved in the library as `CharProd.catalogIso` and is not among the compared statements. Deciding the criterion requires the automorphism groups of the factors.

Goursat's lemma and the block description of automorphisms of a direct product are classical. [Miller (1975)](https://msp.org/pjm/1975/60-2/pjm-v60-n2-p15-s.pdf) treats splitting of normal subgroups. The [source audit](SOURCES.md) lists related work and gaps in the search. Priority is unconfirmed.

## Reproduce the checks

Run these commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution
lake env python3 checks/verify.py
```

The script checks the axioms of every compared theorem and replays all 8 solution modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [Challenge.lean](Challenge.lean) repeats the definitions used in the statements and leaves the proofs as deliberate placeholders. The supplementary [finite check](checks/examples.py) is independent of the Lean proof with this [output](checks/examples.txt).

Benjamin Liu directed the research. OpenAI Codex agents developed the proof, Lean code and manuscript, and separate agents [reviewed them](checks/review.md). Claude Code agents prepared this package, rebuilt the proofs and repeated the checks. There has been no external peer review. The project uses the [Apache-2.0 license](LICENSE).
