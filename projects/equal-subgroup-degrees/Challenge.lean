module

public import Mathlib

@[expose] public section

namespace Csd

open scoped Pointwise

/-- The cyclic subgroups of G, including the trivial subgroup. -/
abbrev CyclicSubs (G : Type) [Group G] := {H : Subgroup G // IsCyclic H}

/-- Ordered pairs of subgroups whose product sets agree in either order. -/
abbrev Pairs (G : Type) [Group G] :=
  {r : Subgroup G × Subgroup G //
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)}

/-- Ordered pairs of cyclic subgroups whose product sets agree in either order. -/
abbrev CyclicPairs (G : Type) [Group G] :=
  {r : Subgroup G × Subgroup G // IsCyclic r.1 ∧ IsCyclic r.2 ∧
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)}

/-- For finite G, the probability that two independent uniform subgroups permute. -/
noncomputable def sd (G : Type) [Group G] : ℚ :=
  (Nat.card (Pairs G) : ℚ) / (Nat.card (Subgroup G) : ℚ)^2

/-- For finite G, the probability that two independent uniform cyclic subgroups permute. -/
noncomputable def csd (G : Type) [Group G] : ℚ :=
  (Nat.card (CyclicPairs G) : ℚ) / (Nat.card (CyclicSubs G) : ℚ)^2

/-- A positive answer to the original existence question. -/
theorem answer : ∃ (G : Type) (_ : Group G), Finite G ∧ csd G = sd G ∧ sd G ≠ 1 := by
  sorry

/-- Both probabilities and the order of the witness are specified. -/
theorem at96 : ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = 96 ∧
    csd G = 5/6 ∧ sd G = 5/6 := by
  sorry

/-- The two parameters are an odd prime p and n = m - 2, with m as in the paper. -/
theorem family (p n : ℕ) (h : p.Prime) (hp : 2 < p) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ Group.IsNilpotent G ∧
      Nat.card G = p * (2^(n+2) * 8) ∧
      csd G = sd G ∧ sd G = 1 - (p:ℚ)*(p-1)/(p+2*(n:ℚ)+3)^2 := by
  sorry

/-- Exact equality is dense even on non-nilpotent groups, including approximation to both endpoints. -/
theorem dense_common (x ε : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (he : 0 < ε) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ Group.IsNilpotent G ∧
      csd G = sd G ∧ sd G < 1 ∧
      |(sd G : ℝ) - x| < ε := by
  sorry

end Csd
