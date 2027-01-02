Internal review notes written by the research agents, kept as recorded. They are not external peer review.

# Independent checks on 1 January 2027

## Source and proof review

The independent reviewer review67 read the original question, the written proof, all nine Lean files and the supplementary realization argument. The reviewer found no mathematical gap. The Lean reading was a source audit, separate from the runner's compilation and kernel checks.

- [Question 2.5, pp. 4–5](https://arxiv.org/pdf/2602.06228v2#page=4) concerns subgroups. The theorem assumes only a finite group, a prime and the $p$-group property. Minimality quantifies over every proper subgroup. Good tests every power and partner. In finite groups nonnegative powers suffice even if integer powers are used.
- The formal pattern encodes lines as maximal subgroups outside the Frattini subgroup. Index $p^2$ supplies rank two by the elementary abelian Frattini quotient theorem. The bound on $F$ becomes exact via `core_height`. A high element lies outside $F$ and belongs to a maximal subgroup. Its $p$-th power attains the bound. Thus the existential formulation and the paper agree.
- The reviewer specifically distinguished the stronger condition on sections in Mann's theorem as quoted in [Amiri, Kashuba and Lima](https://arxiv.org/pdf/2212.03104v3#page=6). The quaternion group of order 16 tests the distinction. The argument establishing constant order over each line was necessary and supplied.
- The report supports an intrinsic structure theorem and the written realization of the prescribed patterns. There is no claim of classification up to isomorphism. Only the main characterization and the accompanying Lean results fall within the kernel checks.

## Second reader

The independent literature reader prior67 assessed the equivalence and good-element argument and found no earlier result giving the whole characterization. This reader supplied a second route to the lower bound using Flake and Thevis, recorded in [literature.md](../SOURCES.md). Neither reader established priority. Both flagged the lack of full access to Mann's original paper.
