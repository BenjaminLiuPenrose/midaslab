# Sources and search limits

**Question.** On some problems regarding LCM-groups, Mihai-Silviu Lazorec. [Publication](https://doi.org/10.1080/00927872.2026.2747763). Question 2.5, page 4 of https://arxiv.org/pdf/2602.06228v2#page=4

**Known before.** The version with all proper sections LCM was treated by [Mann](https://doi.org/10.1016/0021-8693%2876%2990030-2) and [Amiri, Kashuba and Lima](https://arxiv.org/pdf/2212.03104v3#page=6). Part of necessity also follows from [Flake and Thevis](https://publications.rwth-aachen.de/record/918248/files/918248.pdf#page=11).

**Limits.** This is an intrinsic structure theorem, not a classification up to isomorphism. Minimality concerns proper subgroups, as in the source, not proper sections. The Lean pattern bounds the exponent of the Frattini subgroup by $p^k$, and the exact value is proved in the library. The search was limited to indexed and accessible material. Priority is unconfirmed.

## Search notes

The research agents recorded these dated notes during the work on 1 January 2027. Names such as `papers/53.txt` refer to local text copies of the cited papers, and baseline means M0001 to M0012.

1 January 2027 UTC. [M.-S. Lazorec, On some problems regarding LCM-groups](https://doi.org/10.1080/00927872.2026.2747763), Communications in Algebra online 24 October 2026. [Author v2 p.4, Question 2.5](https://arxiv.org/pdf/2602.06228v2#page=4) asks for the structure of a minimal non-LCM-p-group. Rechecked Theorem 2.4 proof and definition, Theorem 2.6 (power closures), Proposition 2.7 and the Q16 warning. Minimal means that all proper subgroups are LCM. In contrast [Amiri–Kashuba–Lima, pp.6–7](https://arxiv.org/pdf/2212.03104v3#page=6) assume all proper sections LCM. They use [Mann Theorem 6](https://doi.org/10.1016/0021-8693%2876%2990030-2) and obtain exponent p² in that narrower setting. This is false under subgroup minimality. The order-p² quotient by the Frattini subgroup for two generators is standard. Neither that fact nor the power closure test supplies the orders on every non-Frattini coset.
 
Queries with the title, 2.5, minimal non-LCM, minimal non-CP2, non-P₂, power subgroups, Frattini and structure on arXiv, indexed Q&A, GitHub, TrureTuring, Clare Lab, Plasma AI, Luminary and formal repositories. No exact general theorem found at first pass. Gaps include the Mann text, paywalled journal bodies, alternate notation and unindexed records. No priority inference. This is a different original question from the uncounted 3.8 in 66-threshold. Some local lemmas are reused from there. No overlap with the 12 baseline subjects.


#### Independent comparison and a further deduction, 1 January 2027

The literature reader also checked indexed web and arXiv, MathOverflow, Math Stack Exchange, GitHub and Lean results under weakly order closed, exponent closed, $CP_2$, $P_2^*$ and related terminology. Compare [Hashemi, Definition 1.1](https://www.m-hikari.com/imf-password2007/65-68-2007/hashemiIMF65-68-2007.pdf) and [Kappe et al., Theorem 4.1](https://people.wou.edu/~wardm/KMMW%20final%20version%20for%20Web.pdf), the latter imposing proper image hypotheses and concentrating on order $p$. No matching full claim was identified.

I rechecked [Flake and Thevis, Strata of p-origamis, pp. 11–12 and 15](https://publications.rwth-aachen.de/record/918248/files/918248.pdf#page=11). Their weak order closure is precisely the LCM test here. Lemma 3.28 expressly takes proper sections. Lemma 3.16 and the argument for Proposition 3.17 give an alternative ingredient for subgroup minimality. Although that proof starts with regularity, the needed equality already follows by applying Lemma 3.16 to the conjugates of the generator commutator.

In detail take a violating pair $x,y$ and $d=\max(o(x),o(y))$. They generate and $G'$ is proper and LCM. Every generating pair $a,b$ satisfies $o([a,b])=\exp G'$ by the preceding argument. Also $a,a^b$ lie in a common normal maximal subgroup, so $\exp G'\le o(a)$. Thus $\exp G'\le d$. Since $F=\langle G',x^p,y^p\rangle$ is LCM we get $\exp F\le d$, with equality because $(xy)^p\in F$ has order at least $d$. The two displayed powers of the generators have order at most $d/p$, so necessarily $\exp G'=d$. Completing any element outside $F$ to a generating pair gives the floor $d$. This also identifies the derived exponent. The formal proof uses the independent root-subgroup argument in Levels.

This comparison supplies an alternative derivation of part of necessity. It requires the exponent argument above and still leaves uniformity over the nonzero points of a line, multiplicities, sufficiency and the good-element calculation. No direct theorem giving the structural equivalence was located. Mann's full original text, private work and incompletely indexed repositories remain gaps.
