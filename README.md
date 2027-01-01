# MidasLab · Mathematics by Benjamin Liu

[![Verify Lean proofs](https://github.com/BenjaminLiuPenrose/midaslab/actions/workflows/verify.yml/badge.svg)](https://github.com/BenjaminLiuPenrose/midaslab/actions/workflows/verify.yml)
[Releases](https://github.com/BenjaminLiuPenrose/midaslab/releases) · [Catalog (JSON)](catalog.json) · [Verification records](verification) · [Citation](CITATION.cff) · [Adding a result](CONTRIBUTING.md)

A collection of mathematical results with reproducible Lean 4 proofs. Each entry links the question, the precise statement proved and the proof files. The projects build independently with their own pinned dependencies.

| ID | Project | Contribution | Materials |
|:---|:---|:---|:---|
| M0002 | [Subgroup diamonds](projects/subgroup-diamonds) | Two strict-decrease conjectures disproved by the same pair of groups | [Paper](projects/subgroup-diamonds/paper/Diamonds.pdf) · [Proofs](projects/subgroup-diamonds/Solution.lean) · [Verification](verification/M0002.json) |
| M0001 | [Erdős #1151 · Chebyshev interpolation](projects/erdos-1151-chebyshev-nodes) | Formalization of three known obstructions | [Statements](projects/erdos-1151-chebyshev-nodes/README.md#statements) · [Proofs](projects/erdos-1151-chebyshev-nodes/Solution.lean) · [Verification](verification/M0001.json) |

## M0002 · Two counterexamples in subgroup lattices

Do diamond counts strictly decrease as the type of an abelian group of fixed order increases lexicographically? The last questions in Problem 5.2 of [Fodor and Tărnăuceanu (2016)](https://arxiv.org/pdf/1312.1429#page=11) and [Tărnăuceanu and Fodor (2013)](https://inf.ucv.ro/~ami/index.php/ami/article/download/470/440#page=6) concern all diamonds and convex diamonds respectively. **Both answers are no.** For these groups of order 64, both counts increase.

| Group | Type, omitting trailing zeros | All diamonds | Convex diamonds |
|:---|:---|---:|---:|
| $C_4^3$ | $(2,2,2)$ | 861 | 189 |
| $C_8 \times C_2^3$ | $(3,1,1,1)$ | 2,177 | 497 |

Lean verifies the order-64 counterexamples. The [paper](projects/subgroup-diamonds/paper/Diamonds.pdf) also gives a written argument for every prime. The separate questions about extrema are outside this result. See [sources and prior work](projects/subgroup-diamonds/SOURCES.md).

## M0001 · Three obstructions for Chebyshev interpolation

[Erdős #1151](https://www.erdosproblems.com/1151) asks about sets of subsequential limits of interpolating polynomials. Every odd row of Chebyshev nodes contains zero, so at zero the interpolants take the value $f(0)$ infinitely often. This rules out the empty target there.

The project also proves that a closed domain of finite clustering must be the whole interval, and that no single function has exactly the two cluster values −1 and 1 at every point. These are three consequences of [Przemek Chojecki’s work](https://www.ulam.ai/research/erdos1151.pdf). [Nicolas Fernando Martini’s earlier Lean development](https://github.com/rolottr/erdos-1151-cluster-sets/tree/4d949636cb15c36f37688591bac86b4036d538cc) includes these conclusions. This entry covers only those three statements and makes no priority claim.

## Reproduce the proofs

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. From the root of a full clone, run the following commands.

```sh
python3 tools/verify.py --index-only --history
python3 tools/verify.py --fetch
```

To build just one project, add its ID, for example `python3 tools/verify.py M0002 --fetch`. Use `--replay` to replay each solution module with `leanchecker`. If memory is limited, set `LEAN_NUM_THREADS=1`. Source ZIPs work without the optional `--history` check.

The build checks each `Solution.lean` theorem against an allowlist of `propext`, `Classical.choice` and `Quot.sound`. The separate `Challenge.lean` files intentionally contain `sorry` placeholders for statement comparison. The solutions do not import those templates.

## Publication and provenance

The complete Git histories of both source projects are part of this repository. The [catalog](catalog.json) records the source commits and exact theorem names. CI compares each imported directory with its original Git tree before building the proofs.

Palomar ran independent mechanical checks on the original commits for [M0002](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53085616038) and [M0001](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51948603544). The [summaries](verification) include the SHA-256 digests of the original reports. Mechanical verification alone establishes neither peer review nor permanent registry inclusion.

Benjamin Liu directed the projects and maintains the collection. OpenAI Codex agents contributed to research, proof development, verification and writing. See each project for its credits. The organization of the collection draws on [Clare Lab’s mathematics repository](https://github.com/clareLab/math).

Cite the [versioned release](https://github.com/BenjaminLiuPenrose/midaslab/releases), the project ID and the original mathematical sources. Licensed under [Apache 2.0](LICENSE).
