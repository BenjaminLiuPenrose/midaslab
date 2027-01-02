Internal review notes written by the research agents, kept as recorded. They are not external peer review.

# Independent scrutiny, 1 January 2027

The critical reviewer, separate from the proof author and the first literature reviewer, was given the source location and project directory. They read papers/103.txt pp. 4–6, [preprint](https://arxiv.org/abs/1811.07477) p. 7, paper.md, and all ten Lean files. They confirmed the following points.

* The quantifiers are existential in the group and universal over primes and positive exponents. The product in CD.measure uses the full elementwise centralizer. The cardinality in CD.Two counts the range over all subgroups. The finite group witness in CD.orders need not have any additional structure. CD.necessity even permits any universe. Prime two and exponent one are included.
* Maximality is inside the abelian subgroups missing z. Every nontrivial cyclic subgroup of the quotient has abelian preimage strictly containing B. This gives the unique subgroup of order p and the two inequalities. The commuting argument and the exclusion of central elements of order p² are sound. The projection calculation for the odd case uses the actual group operation and the prime field.
* No proof or semantic defect was reported. This is a source-level review. Build, axiom and replay results are recorded separately.

As a cross-check the reviewer gave a shortcut for the quotient step using the classical classification recalled on p. 2 of Tărnăuceanu. If Q is cyclic, inequality (1) on a generator forces |Q| ≤ p. If Q is generalized quaternion, p = 2 and a cyclic subgroup of index two gives (|Q|/2)² ≤ 2|Q|, hence |Q| = 8. This shortcut still needs the maximal-subgroup selection with the missing-element constraint, the centralizer quotient construction and the measure bounds. The classification-free Lean proof does not import the classification.

The reviewer flagged [Cocke–McCulloch, Proposition 16](https://link.springer.com/article/10.1007/s00013-024-02015-8). That result assumes equality of the centralizer lattice and Chermak–Delgado lattice. The two-value hypothesis supplies no such assumption. See the source record for the limits of the prior-art search.
