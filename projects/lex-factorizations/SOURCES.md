# Ordering abelian groups by their factorization numbers

Source and priority check, 1 January 2027 UTC.

## Exact question and conventions

The **Open problem** following Conjecture 6 in Marius Tărnăuceanu, *On the factorization numbers of some finite p-groups*, Ars Combinatoria 128 (2016), 3–9, [printed p. 6](https://combinatorialpress.com/article/ars/Volume%20128/volume-128-paper-1.pdf#page=4), [arXiv p. 4](https://arxiv.org/pdf/1502.04778#page=4), has two parts. The first requests an explicit calculation of $F_2$ for arbitrary finite abelian $p$-groups. The second asks whether two partitions of the same $n$, with associated groups $G_\tau$ and $G_{\tau'}$ of order $p^n$, satisfy
$$
F_2(G_\tau)\ge F_2(G_{\tau'}) \quad\Longleftrightarrow\quad \tau\preceq_{\rm lex}\tau'.
$$

The author's [habilitation thesis, Problem 18 on printed p. 200](https://www.math.uaic.ro/~martar/pdf/teza%20abilitare/teza%20abilitare.pdf#page=209) repeats the question. His [definition on printed p. 119](https://www.math.uaic.ro/~martar/pdf/teza%20abilitare/teza%20abilitare.pdf#page=128) uses decreasing cyclic exponents, padded on the right with zeros to length $n$, comparing the largest part first. See also [Tărnăuceanu and Fodor, p. 3](https://arxiv.org/pdf/1805.11693#page=3), which concerns a different statistic. No equal-rank hypothesis appears in the question. The [definition on p. 3](https://combinatorialpress.com/article/ars/Volume%20128/volume-128-paper-1.pdf#page=1) and [example on p. 5](https://combinatorialpress.com/article/ars/Volume%20128/volume-128-paper-1.pdf#page=3) count ordered pairs of subgroups with set product the entire group. In particular $F_2(C_p)=3$.

## Prior general formulas

1. [Saeedi and Farrokhi, Glasgow Math. J. 54 (2012)](https://doi.org/10.1017/S0017089511000644) study the invariant for several classes, including cyclic and elementary abelian groups. Their order counts for elementary groups alone cannot decide the order comparison for arbitrary types.
2. M. Farrokhi D. G., [*Factorization numbers of finite abelian groups*, Int. J. Group Theory 2(2) (2013), 1–8](https://doi.org/10.22108/ijgt.2013.1599), gives an arbitrary-rank algorithm. The journal PDF reports receipt on 25 February 2012 and acceptance on 11 August 2012. The title page of Tărnăuceanu's published scan bears 8 March 2012, before Farrokhi's publication. In [Lemma 2.3, Corollary 2.4 and Theorem 2.5, p. 4](https://ijgt.ui.ac.ir/article_1599_d60a3f52cceb029f5491bdf3a82f9f20.pdf#page=4), $N_\lambda(\mu)$ counts subgroups of type $\mu$ by dividing the number of injections by the automorphism count. With $L_\lambda=\sum_{\mu\subseteq\lambda}N_\lambda(\mu)$, the recurrence is
$$
 F_\lambda=L_\lambda^2-\sum_{\mu\subsetneq\lambda}N_\lambda(\mu)F_\mu .
$$
Every ordered subgroup pair has a unique product subgroup. Grouping all pairs by this subgroup proves the recurrence. Expanding it into an alternating sum over strict type chains is a direct consequence. These observations preclude a claim to the first arbitrary-rank computation.
3. Exercise caution with [Farrokhi's Theorem 2.8, p. 6](https://ijgt.ui.ac.ir/article_1599_d60a3f52cceb029f5491bdf3a82f9f20.pdf#page=6). The formula as displayed appears to undercount already for $G=C_{p^2}$. With the definitions on p. 2, $G^p=C_p$ and $n=d(\Omega_1(G))-d(\Omega_1(G^p))=0$. Only $i=j=0$ occurs. Every factor in the outer sum is one, since a subgroup of $C_p$ has rank 0 or 1 and $d(A)^2=d(A)$. The displayed sum thus gives three. The subgroup lattice of $C_{p^2}$ is a three-element chain, giving $3^2-2^2=5$ ordered pairs with full product. The proof requires an auxiliary subgroup $U$ disjoint from $G^p$, missing the possibility $Y=G^p$ with $Y^p=1$. This issue leaves the separate recurrence in Theorem 2.5 intact.
4. [Tărnăuceanu, 2016, equation (2)](https://arxiv.org/pdf/1502.04778#page=2) gives a Möbius sum for abelian groups and explicit formulas for elementary groups and rank two. The [rank-three follow-up, Theorem 3 and Corollary 4](https://arxiv.org/pdf/1604.04973#page=3) cites Farrokhi and treats rank three. No lexicographic comparison appears in that follow-up.

## Check on the two polynomials

For $A=C_{p^2}^3$, [arXiv example (b)](https://arxiv.org/pdf/1604.04973#page=3) and the [author's PDF, example (b)](https://www.math.uaic.ro/~martar/pdf/articole/articol%2081.pdf#page=3) display $7p^7$ in the expanded polynomial. Substituting Theorem 2 into Corollary 4 with $\lambda=2$ gives $8p^7$ instead. One can verify the coefficient directly. The term $f(2,2,2)^2$ contributes $2\cdot3\cdot4=24$. The term $-(1+p+p^2)f(2,2,1)^2$ contributes $-(4+24)=-28$. The term $p(1+p+p^2)f(2,1,1)^2$ contributes $16$, and $-p^3 f(1,1,1)^2$ contributes $-4$. Their sum is $8$. The [journal index](https://combinatorialpress.com/jcmcc/vol105/) lists the article at pp. 77–80. The printed example there was not accessible to check.

For $B=C_{p^3}\times C_p^3$, I independently expanded the recurrence in Theorem 2.5 using injection counts. This recovers the same polynomials as the separate Möbius and Gaussian-binomial check.
$$
\begin{aligned}
 F_2(A)&=5p^8+8p^7+16p^6+15p^5+21p^4+16p^3+20p^2+11p+13,\\
 F_2(B)&=5p^8+15p^7+37p^6+31p^5+30p^4+27p^3+20p^2+11p+13,\\
 F_2(B)-F_2(A)&=p^3(7p^4+21p^3+16p^2+9p+11).
\end{aligned}
$$
At $p=2$ these are 4,387 and 7,371, a difference of 2,984. The alternate computation uses, for each subgroup type $\mu$ with nonincreasing positive parts, the number of injective homomorphisms
$$
 I(\mu,\lambda)=\prod_{j=1}^{\ell(\mu)}
 (p^{\lambda'_{\mu_j}}-p^{j-1})p^{\sum_i\min(\lambda_i,\mu_j-1)} ,
 \qquad N_\lambda(\mu)=I(\mu,\lambda)/I(\mu,\mu).
$$
The term in parentheses counts independent images of order-$p$ multiples of the generators, and the remaining power counts their lifts. This check uses symbolic arithmetic. Its scope is distinct from any Lean certification of a concrete pair.

## Search for previous answers to the comparison

I found no public answer to the ordering question in the records checked. This does not establish priority.

* The [author's bibliography](https://www.math.uaic.ro/~martar/articles.html) lists nine citing works for the original article. [OpenAlex for Tărnăuceanu](https://api.openalex.org/works?filter=cites:W1535833513) returned six, [Farrokhi](https://api.openalex.org/works?filter=cites:W1948935600) three, [Saeedi–Farrokhi](https://api.openalex.org/works?filter=cites:W2319465854) nineteen and the [rank-three preprint](https://api.openalex.org/works?filter=cites:W2341745237) none. These sets overlap. The results include [cyclic subgroup factorizations](https://arxiv.org/abs/1702.01433), [permutability via spectra](https://arxiv.org/abs/2304.08170) and restricted classes. The [2021 open-problem list](https://topology.nipissingu.ca/tp/reprints/v57/tp57016.pdf) cites the original article. I found no ordering answer there.
* Web searches covered both spellings of factorization, both spellings of Tărnăuceanu, Farrokhi, the exact titles and arXiv numbers, partitions, lexicographic order, monotonicity, rank, counterexamples, possible corrections, and the two order-64 counts. Searches targeting MathOverflow, Math Stack Exchange, GitHub, Zenodo, arXiv and ProofForum returned no specific competing result.
* [GitHub commit searches](https://github.com/search?q=%22factorization+number%22+%22lexicographic%22&type=commits) returned no hits for the identifier, factorization number with lexicographic or p-group, factorization numbers with abelian, or either author paired with factorization. Issue search found no hit for 1502.04778. [TrureTuring issue 31395](https://github.com/the-omega-institute/trureturing/issues/31395) concerns a different conjecture on subgroup commutativity. The [Clare Lab catalog](https://math.clarelab.moe/index.json), [OpenAI overview](https://github.com/openai/math/blob/main/overview.tex), [TrureTuring sitemap](https://www.trureturing.org/sitemap.xml), [Palomar](https://data.palomar-registry.org/api/v1/results?q=1502.04778) and [Hexagon](https://hexagonmath.org/search?q=%22factorization%20number%22) disclosed no matching result. The two Hexagon hits for the unaccented surname concerned Chermak–Delgado ratios and the group-theoretical Gauss function.
* Limits include GitHub rate limits on four further issue searches, incomplete citation indexing, nonpublic work, variant terminology, unavailable Chinese full texts and the inaccessible journal version of the rank-three example. Some records were screened by title or abstract only. I found no correction notice for the two formula issues described above. An unsuccessful search cannot exclude one.
