# Source and priority check for perfect totient groups

**Checked on 1 January 2027 UTC.** The open question appears in a published journal article. No earlier solution surfaced in the material checked. The coverage gaps below preclude a priority claim.

## Published question

Marius Tărnăuceanu, [*Perfect totient groups*](https://pubs.ub.ro/article/5962), *Scientific Studies and Research. Series Mathematics and Informatics* **35** (2025), no. 2, 65–70, MR5048738. The [journal PDF](https://pubs.ub.ro/uploads/articole/5962/1771576782_0582434323e658c1c734.pdf#page=4) and [author's copy](https://www.math.uaic.ro/~martar/pdf/articole/articol%20149.pdf#page=4) agree. The question follows Proposition 6 on printed p. 68. The journal landing page lists issue 1, while the printed article says issue 2. The citation here follows the printed article.

> Are there (non-cyclic) PT-groups whose orders are not PT-numbers?

The [definitions on printed p. 66](https://pubs.ub.ro/uploads/articole/5962/1771576782_0582434323e658c1c734.pdf#page=2) specify two different starting terms for the iteration.

* For a finite group $G$, $\varphi(G)$ counts **elements** whose order equals the exponent of $G$. The exponent is the least common multiple of all element orders. Counting cyclic subgroups or elements of the largest occurring order can give a different number.
* For a positive integer $n$, $\varphi(n)$ is Euler's totient. After the first term, both iterations use the ordinary integer totient.
* In both cases the first term has index one. Include the first term equal to $1$ exactly once, then stop. A first term of zero cannot give the required terminating sequence. No zeroth iterate is included.

Equivalently, let $T(m)$ sum the sequence $m,\varphi(m),\varphi^2(m),\ldots$ through its first $1$, for $m\ge1$. An affirmative answer requires a finite group with $\varphi(G)>0$ satisfying

$$
T(\varphi(G))=|G| \qquad\text{and}\qquad T(\varphi(|G|))\ne|G|.
$$

A cyclic group cannot witness both because its two starting terms coincide. The author's Theorem 4 provides some noncyclic PT-groups of perfect totient **order**. Those groups satisfy only the first required condition. The final paragraph reports searches in three families of order $p^2q$ for distinct primes. It places no such restriction on the question.

## Check of the example

For $G=C_3^2\times C_{38855}$ the coprime factors have exponents $3$ and $38855=5\cdot19\cdot409$. The first factor contributes its eight nonidentity elements and the second contributes its $4\cdot18\cdot408$ generators. The group has order $349695$. Its starting term is $235008$, whereas the integer starting term is $176256$.

| Starting term | Prefix of the iteration | Remaining terms | Total |
| --- | --- | --- | --- |
| Group | 235008, 73728, 24576 | 8192, 4096, …, 2, 1 | 349695 |
| Integer | 176256, 55296, 18432, 6144 | 2048, 1024, …, 2, 1 | 260223 |

The remaining terms halve at every step. The two totals settle the existence question without asserting minimality.

## Literature and public claims

* The [author's bibliography](https://www.math.uaic.ro/~martar/articles.html) lists the paper and review identifier. I found no linked correction, continuation or citing item resolving this question. Searches included “perfect totient groups”, “perfect totient group”, “PT-groups” together with “PT-numbers”, “non-cyclic”, “iterated totients”, “exponent”, the author's name with and without diacritics, and MR5048738. They included searches directed at arXiv, MathOverflow, GitHub and Zenodo, and searches for 2026 claims, proofs and counterexamples. Additional web searches combining 349695 with 235008 and “totient”, and 38855 or 349695 with the author's name or “perfect totient groups”, found no prior use of the witness. Searches for the two nonabelian examples using 8019 with 5940 and wreath products, and 22743 with 16632, also turned up no earlier answer.
* A [Zenodo exact-phrase query](https://zenodo.org/api/records?q=%22perfect%20totient%20groups%22&size=3) returned no records. [OpenAlex](https://api.openalex.org/works?filter=title.search:perfect%20totient%20groups&per_page=5) and [zbMATH](https://api.zbmath.org/v1/document/_search?search_string=ti%3A%22Perfect%20totient%20groups%22) did not recover the original paper by title. [Crossref](https://api.crossref.org/works?query.title=perfect%20totient%20groups&rows=5) returned related number-theory titles in its leading results. Semantic Scholar rate-limited the search. These limitations prevented a comprehensive forward citation check.
* Searches for perfect totient **numbers** also return work on the purely integer iteration, such as [Iannucci, Moujie and Cohen (2003)](https://cs.uwaterloo.ca/journals/JIS/VOL6/Cohen2/cohen50.html). The group question compares two different sums at the same group order. General results on a single integer iteration do not by themselves settle that comparison.

## Formal proof and project indexes

I found no matching title in the [Clare Lab index](https://math.clarelab.moe/index.json), [TrureTuring conjectures](https://www.trureturing.org/conjectures.html?lang=en), [Math Discoveries blueprints](https://mathdiscoveries.org/blueprints), [OpenAI math overview](https://github.com/openai/math/blob/main/overview.tex), or [Palomar query](https://data.palomar-registry.org/api/v1/results?q=perfect%20totient). GitHub searches for the exact title in [commit metadata](https://github.com/search?q=%22perfect+totient+groups%22&type=commits) and [issues](https://github.com/search?q=%22perfect+totient+groups%22&type=issues) returned no hits. A commit search combining 349695, 235008 and “totient” also found no match. GitHub rate-limited further numerical searches.

Repository path checks included [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), [Clare Lab Math](https://github.com/clareLab/math), [solved-conjectures](https://github.com/sparklesviii23/solved-conjectures), [OpenAI math](https://github.com/openai/math), [TrureTuring](https://github.com/the-omega-institute/trureturing) and [Open Math Agents](https://github.com/lefttosolve2/open-math-agents). TrureTuring includes separate work on Tărnăuceanu's normality degree, a Gauss formula and reciprocal subgroup orders. The listings for OpenAI math, TrureTuring and Open Math Agents were truncated. The searches covered names and available metadata and did not inspect all theorem bodies.

The search could miss work published under unrelated titles, very recent preprints or discussions, other languages, unindexed material, private correspondence and unpublished proofs. These checks concern priority only. Mathematical and formal correctness must be assessed separately.
