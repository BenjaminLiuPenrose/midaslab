# Problem 2.6 and the three formalized restrictions

**Literature screen, 1 January 2027 UTC.** We found no prior complete answer to Problem 2.6 in the materials checked. The search does not establish priority.

## Questions

Mihai-Silviu Lazorec and Marius Tărnăuceanu, [Finite groups with two relative subgroup commutativity degrees](https://doi.org/10.5486/PMD.2019.8290), Publ. Math. Debrecen 94 (2019), 157–169, [pp. 157–158](https://publi.math.unideb.hu/paper/2285/download/10_5486_PMD_2019_8290.pdf#page=1) and [p. 163, Problems 2.6 and 2.7](https://publi.math.unideb.hu/paper/2285/download/10_5486_PMD_2019_8290.pdf#page=7). The [preprint, p. 9](https://arxiv.org/pdf/1801.09133#page=9) numbers these 5.1 and 5.2.

For a finite group $G$, write $L(G)$ for its whole subgroup lattice. The function takes $H\le G$ to the probability that $AB=BA$ as product sets when $A\in L(H)$ and $B\in L(G)$ are chosen independently and uniformly. Both $H=1$ and $H=G$ are included. The class $\mathcal C$ consists of the groups for which the image of this function has exactly two elements.

* **Problem 2.6** asks whether $\mathcal C$ consists precisely of the groups $S_3\times K$ with $K$ a finite Iwasawa group of order coprime to six. Corollary 2.5 already proves inclusion of this list. The missing part is necessity.
* **Problem 2.7** asks whether any finite nilpotent group belongs to $\mathcal C$. [M0010](https://github.com/BenjaminLiuPenrose/midaslab/tree/fb91f8473c91cdbf5aa2798d43a3a4c920b2fd82/projects/nilpotent-relative-degrees) excludes nilpotent groups in Lean.

The source proves special cases with one or two conjugacy classes of non-normal subgroups in Theorems 2.3–2.4, gives a sufficient exclusion criterion in Proposition 3.1, and treats several families including the dihedral classification in Theorem 3.3. The coprime product property is already recorded on p. 158 and in [Tărnăuceanu, Addendum, pp. 364–365](https://www.math.uaic.ro/~martar/pdf/articole/articol%2046.pdf#page=2).

## The counting lemma

The subgroup count modulo $p$ in the proof follows by summing Frobenius's fixed-order congruence. See [Sambale, Theorem 1 and reference 5](https://sambale.be/pdfs/frobenius.pdf#page=1). MidasLab M0010 gives a direct count using homomorphisms. The present manuscript invokes the congruence on page 2. We make no claim of novelty for the congruence.

## Follow-up literature and claims

The [OpenAlex citing list](https://api.openalex.org/works?filter=cites:W2785627747) and [Semantic Scholar citing list](https://api.semanticscholar.org/graph/v1/paper/DOI:10.5486/PMD.2019.8290?fields=title,citations.title) returned the same two records. The [author’s publication list](https://www.math.uaic.ro/~martar/articles.html) under MR 3912235 names the first, while [Crossref](https://api.crossref.org/works/10.5486/PMD.2019.8290) supplied no further citation.

* [Lazorec, Filomat 33 (2019), 4021–4032, §3](https://www.pmf.ni.ac.rs/filomat-content/2019/33-13/33-13-4-10215.pdf#page=3) considers the analogous relative statistic with **both choices cyclic**. Its Problem 5.2 compares two image sizes, a different problem.
* [Tărnăuceanu, Minimal Non-Iwasawa Finite Groups, pp. 4–5](https://www.math.uaic.ro/~martar/pdf/articole/articol%2099.pdf#page=4) labels the relevant class $C_g$. Its Problem 2 asks instead for $C_f$, the two-value condition on the intrinsic statistic $sd(H)$ with both choices in $H$.
* SCOPE entries from 4 October 2026 compute relative profiles for [an elementary abelian kernel with irreducible action](https://github.com/SCOPE-Science/SCOPE2026/blob/cfccfed41820e2f4653cd9b50e69902f00b00ccd/2026/10/04/relative-subgroup-commutativity-in-irreducible-elementary-abelia--1b67205cf879/RESULT.md) and [a cyclic prime-power kernel](https://github.com/SCOPE-Science/SCOPE2026/blob/39f6f05ddb927bf35d885f87dba3cce477eac8c6/2026/10/04/relative-subgroup-commutativity-for-c-p-a-rtimes-c-q-frobenius-g--3adbc2b11ff3/RESULT.md). These concern particular non-nilpotent Frobenius groups. A [third entry](https://github.com/SCOPE-Science/SCOPE2026/commit/44b7b8df94440d91d15d1b5165f8033ed7d07ea5) concerns five relative cyclic values. We checked scope without independently certifying the arguments.
* The [Google DeepMind formal-papers Lean source](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/GroupTheory/LatticeNormalReflection/MousaviConverse.lean) cites the original preprint for groups with two conjugacy classes of non-normal subgroups. It does not classify groups with two relative probability values.

## Search coverage and gaps

Queries used the title, DOI, preprint number, both numberings, author names, relative subgroup commutativity or permutability, nilpotence, and variants with S3 or Iwasawa. The [OpenAlex exact-phrase search](https://api.openalex.org/works?search=%22relative%20subgroup%20commutativity%22) returned eight records. We screened titles in wider searches and checked the two citing papers directly. Web searches including arXiv, Zenodo, MathOverflow and Romanian terms yielded no other matching claims. We also checked [GitHub issues](https://github.com/search?q=%22relative+subgroup+commutativity%22&type=issues), [commits](https://github.com/search?q=%22relative+subgroup+commutativity%22&type=commits), [code](https://github.com/search?q=%221801.09133%22&type=code), [Palomar](https://data.palomar-registry.org/api/v1/results?q=subgroup%20commutativity), the [Clare Lab index](https://math.clarelab.moe/index.json) and the [TrureTuring list](https://www.trureturing.org/conjectures.html?lang=en). Search matches involving the relative commuting probability of elements use different sample spaces.

The sources index different sets of citations. Code searches can miss formalizations using other names or notation, and full texts of all theses, non-indexed preprints, private manuscripts and very recent work are outside the search. We found no unresolved claim of a complete solution to Problem 2.6. There is no claim of mathematical or formal priority.

## Additional repository checks

- TrureTuring [#31395](https://github.com/the-omega-institute/trureturing/issues/31395) concerns the minimum over sections, [#45237](https://github.com/the-omega-institute/trureturing/issues/45237) concerns generalized dicyclic groups, and [#28774](https://github.com/the-omega-institute/trureturing/issues/28774) concerns the normality degree. [Zenodo 25745110](https://zenodo.org/records/25745110) and [25657015](https://zenodo.org/records/25657015) concern ordinary degrees and asymptotic formulas.

Searches included the title, arXiv identifier, authors, problem numbers, Iwasawa groups, nilpotence, “relative subgroup commutativity”, and Lean names such as subgroupCommutativityDegree. We checked indexed web results, MathOverflow, Math Stack Exchange, [GitHub issues](https://github.com/search?q=%22relative+subgroup+commutativity%22&type=issues), commit titles, code, [TrureTuring](https://www.trureturing.org/conjectures.html?lang=en), [Zenodo](https://zenodo.org/api/records?q=%22relative%20subgroup%20commutativity%22), [Palomar](https://data.palomar-registry.org/api/v1/results?q=subgroup%20commutativity), [Clare Lab](https://math.clarelab.moe/index.json), and [Math Discoveries](https://mathdiscoveries.org/blueprints).

Path scans covered DeepMind Formal Conjectures and Formal Papers 2018 and Clare Lab. The main DeepMind Formal Papers tree and trees for OpenAI math, TrureTuring, Open Math Agents and Blake Stone were truncated by GitHub. Public indexes, commit titles and filenames can miss detailed theorems, equivalent formulations, unindexed or newly uploaded work. Private material and exhaustive manual verification of all related formulas were outside this search.

## The contribution in M0012

On 1 January 2027 UTC we rechecked the [journal question on p. 163](https://publi.math.unideb.hu/paper/2285/download/10_5486_PMD_2019_8290.pdf#page=7) and repeated the title and classification searches with S3, Iwasawa, arXiv, GitHub and Zenodo. We found no earlier complete classification. The limitations above apply.

The [accompanying manuscript](paper/Classification.pdf) presents a written proof of necessity in Problem 2.6. The three [Lean statements](Solution.lean) cover the prime quotient on page 2, the resulting permutability condition on that page and the existence of an action of prime order on page 3. The steps from that action to the full classification remain outside the formalization. Two internal Codex reviews examined the manuscript. External peer review and priority remain unconfirmed.

- [M0010](https://github.com/BenjaminLiuPenrose/midaslab/tree/fb91f8473c91cdbf5aa2798d43a3a4c920b2fd82/projects/nilpotent-relative-degrees) provides the definition of the relative probability, normalized integral weights, weighted orbit counting and exclusion of the nilpotent case. The new argument partitions the subgroup lattice by joining with a fixed subgroup.
- [M0011](https://github.com/BenjaminLiuPenrose/midaslab/tree/d26038ef9cb15bf9a5d0a1664a585410d6a45b29/projects/cyclic-relative-gap) supplies the argument producing an action at distinct primes. This project adapts its subgroup-product and prime-order arguments. M0011 samples two cyclic subgroups, while the experiment in Problem 2.6 includes all subgroups.
- Both earlier MidasLab projects use the Apache-2.0 license. Their reused modules are included in this package.
