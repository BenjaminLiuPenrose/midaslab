# Sources and scope of the cyclicity-degree problem

**Literature check on 1 January 2027 (UTC).** I found two public statements of
the conjecture and no prior proof or counterexample in the material examined.
The question was omitted from the revised paper. Its subsequent status is
uncertain, and this search cannot establish priority.

## Which question?

For a finite group $G$, let $C(G)$ be the cyclic subgroups and $L(G)$ all
subgroups. Both sets include the trivial subgroup. The cyclicity degree is
$|C(G)|/|L(G)|$. Fix a prime $p$ and an order $p^n$. The conjecture asks
whether the **unique minimizer up to isomorphism among abelian groups** of
this order is $E=(C_p)^n$.

* Marius Tărnăuceanu and László Tóth, *Cyclicity degrees of finite groups*,
  [arXiv:1406.6899v1, p. 18, Conjecture 4.0.5(b)](https://arxiv.org/pdf/1406.6899v1#page=18),
  26 June 2014. The next paragraph suggests considering more general groups.
* Marius Tărnăuceanu, *Contributions to the study of subgroup lattices*,
  [2014 habilitation thesis, printed p. 116, Conjecture 37(b)](https://www.math.uaic.ro/~martar/pdf/teza%20abilitare/teza%20abilitare.pdf#page=125).
  The two formulations have the same scope. In both, part (a) concerns the
  maximum **number** of cyclic subgroups, a separate assertion.

[Solution.lean](Solution.lean) states the abelian case as
**CyclicProof.conjecture_4_0_5_b**. The theorem **CyclicProof.minimum**
extends the inequality and the equality characterization to arbitrary finite
groups of order $p^n$. This extension goes beyond the named conjecture.

### What changed in publication?

The [version history](https://arxiv.org/abs/1406.6899) dates the revision
to 7 April 2015. Comparing the end of §4 and the start of §5 in
[v2, p. 17](https://arxiv.org/pdf/1406.6899v2#page=17) and in the
[author's copy, printed p. 503](https://www.math.uaic.ro/~martar/pdf/articole/articol%2072.pdf#page=15)
of the [journal article, *Acta Mathematica Hungarica* 145 (2015), 489–504](https://doi.org/10.1007/s10474-015-0480-2)
shows that both retain a theorem **restricted to rank two**. Its minimizing
group has the two exponents as close as possible. For $n>2$ the elementary
abelian group of order $p^n$ lies outside that class. Both texts then ask
about density and realization of rational values. The unrestricted-rank
conjecture and several other v1 questions are absent. I found no explanation
for this omission in the version notes or the paper. It provides no evidence
either way about a solution. Cite v1 or the thesis for the conjecture.

## Closely related results checked

| Source | Relevance and distinction |
| --- | --- |
| [Tóth, *On the number of cyclic subgroups of a finite Abelian group*](https://ssmr.ro/bulletin/pdf/55-4/Toth.pdf) and [Lazorec, Shen and Tărnăuceanu on the second minimum and maximum](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/second-minimummaximum-value-of-the-number-of-cyclic-subgroups-of-finite-pgroups/7C3604E378B700F2471912BEF2118B1D) | These concern counts of cyclic subgroups. Comparing those counts alone leaves the varying denominator uncontrolled. |
| [Lazorec, *A connection between the number of subgroups and the order of a finite group*](https://arxiv.org/pdf/1901.06425) and [de Andrade and da Cruz, *A note on connecting multiplicative functions defined on finite groups*](https://arxiv.org/pdf/2509.09166) | The first studies the subgroup count divided by group order. The second connects this and other functions, including the cyclicity degree as a quotient. I found no optimization of that quotient over all groups of a fixed prime-power order. |
| [Lazorec, *Element orders in extraspecial groups*, §3](https://arxiv.org/pdf/2405.04141) and [Sharma and Reddy, *Groups having 12 cyclic subgroups*, §4](https://doi.org/10.1017/S0004972725100427) | The density results address the question retained in §5. Density allows group orders to vary. |
| [Liu, Ma and Meng, *On the number of non-cyclic subgroups of finite p-groups*, Theorem 1.1](https://arxiv.org/pdf/2603.16498#page=2) | The same elementary abelian model maximizes the number of noncyclic subgroups. Minimizing cyclicity degree would equivalently maximize the **fraction** of noncyclic subgroups. An upper bound on the number alone does not imply this. |
| [de Andrade and da Cruz, *Proportion of Simple Subgroups in Finite Groups and Their Applications*](https://arxiv.org/pdf/2606.17488) | For a finite $p$-group the simple subgroups have order $p$. This leaves out the trivial subgroup and all larger cyclic subgroups. |
| [Guerra, Mastrogiacomo and Spiga, *Counting subgroups of a finite group containing a prescribed subgroup*, Proposition 2.1](https://arxiv.org/pdf/2505.00413#page=3) | An established Gaussian upper bound controls the number of overgroups in a specified layer of a finite $p$-group. It applies to a prescribed subgroup without a normality assumption. This is the unweighted comparison used in the argument below. |

## Mathematical cross-check

Write $S_k(G)$ for the number of subgroups of order $p^k$ and $F_G(A,k)$
for the number of those containing $A$. Let $c=|C(G)|-1$ and $e=|C(E)|-1$.
The distinction between weighted and unweighted counts is essential.

* For $|A|=p^a$ with $1\le a\le k<n$, the Gaussian bound gives
  $F_G(A,k)\le \binom{n-a}{k-a}_p$. Reducing $a$ by one multiplies the
  Gaussian coefficient by $(p^{n-a+1}-1)/(p^{k-a+1}-1)\ge p$.
  Thus $p^{a-1} F_G(A,k)\le F_E(B,k)$ for any line $B$ in $E$.
  If $a>k$ the left side vanishes. The restriction $k<n$ matters.
  [Interval.lean](CyclicProof/Interval.lean) derives these comparisons by
  counting incidences, without passing to a quotient by a nonnormal subgroup.
* Count pairs of a subgroup of order $p^k$ and a nonidentity element in it.
  Grouping by the cyclic subgroup generated by the element gives a contribution
  $(p-1)p^{a-1} F_G(A,k)$ from each nontrivial cyclic $A$ of order $p^a$.
  Comparing each contribution with each line in $E$ gives
  $eS_k(G)\le cS_k(E)$ for $1\le k<n$. Separately, each nontrivial cyclic
  subgroup has at least $p-1$ generators, so $c\le e$.
* For $n\ge2$ write $s=S_1(G)$ and let $t,u$ sum the layers $2\le k<n$
  in $G,E$ respectively. Then $te\le uc$ and $t\le u$. If some element has
  order greater than $p$, then $s<c$, since there is a nontrivial cyclic
  subgroup outside the order-$p$ layer. Consequently
  $(1+e)(2+s+t)\le(1+e)(1+c)+(1+c)u<(1+c)(2+e+u)$.
  This also covers $n=2$ with empty sums.
* If every element has order dividing $p$, then $c=e$ and $s=c$ for
  $n\ge2$. Commutativity gives a vector space over the prime field. For a
  nonabelian group, $n\ge3$ and every index-$p$ subgroup contains a fixed
  order-$p$ subgroup of the commutator subgroup, because such index-$p$
  subgroups are normal with cyclic quotient. The unweighted comparison
  bounds this layer by the hyperplanes containing a given line in $E$.
  Some hyperplane omits that line, so $t<u$. This handles the potential
  equality obstruction from nonabelian groups of exponent $p$.
  For $n=0,1$ there is only one isomorphism class.

## Search coverage and limits

The search used the conjecture numbers, both authors' names with spelling
variants, the arXiv identifier, and variants of “cyclicity degree”, “proportion
of cyclic subgroups”, “ratio of cyclic to all subgroups”, “elementary abelian”,
and “minimum”. It also covered the complementary fraction, the two counts
normalized by group order, and subgroup counts by order. English searches
were supplemented by searches in Romanian, French, Russian and Chinese.

* I checked the [author's bibliography](https://www.math.uaic.ro/~martar/articles.html),
  the 21 citing records in [OpenAlex](https://api.openalex.org/works?filter=cites:W2027322457&per_page=100)
  and 19 in [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s10474-015-0480-2/citations?fields=title),
  [zbMATH](https://zbmath.org/1348.20027), arXiv and indexed web results.
  These sources overlap. I checked relevant statements in accessible texts,
  with only titles or metadata available for some records.
* Searches for public discussion or claims included
  [MathOverflow](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=cyclicity%20degree),
  [Zenodo](https://zenodo.org/search?q=%22cyclicity%20degree%22),
  [GitHub issues](https://github.com/search?q=%221406.6899v1%22&type=issues)
  and [commit metadata](https://github.com/search?q=%22T%C4%83rn%C4%83uceanu%22+%22cyclicity%22&type=commits).
* The formalization search included [Palomar](https://data.palomar-registry.org/api/v1/results?q=cyclicity%20degree),
  [Clare Lab](https://math.clarelab.moe/index.json), the
  [TrureTuring site index](https://www.trureturing.org/sitemap.xml) and public
  repository paths in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures),
  [Clare Lab Math](https://github.com/clareLab/math),
  [solved-conjectures](https://github.com/sparklesviii23/solved-conjectures),
  [TrureTuring](https://github.com/the-omega-institute/trureturing),
  [Blake Stone Math](https://github.com/blakestone-x/math),
  [Sniper](https://github.com/FlareZ123/sniper) and
  [Open Math Agents](https://github.com/lefttosolve2/open-math-agents).
  A [Tărnăuceanu formalization concerning normality degree](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/FiniteGroups/NormalityDegree/TarnauceanuRationalRealization.html)
  uses normal subgroups and concerns rational realization.

Repository searches covered indexed names and metadata. Some file listings
were truncated, and theorem bodies were not exhaustively searched. Citation
lists for the journal version may be especially incomplete for a question
omitted from that version. Equivalent formulations, recent or unindexed
preprints, inaccessible theses, private communications and unpublished
proofs could all escape these checks.
