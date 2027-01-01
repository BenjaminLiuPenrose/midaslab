module

public import Mathlib

@[expose] public section

namespace Gap

open scoped Pointwise Classical

/-- Relative cyclic subgroup commutativity degree, with the first subgroup
represented by its image in the ambient group. -/
noncomputable def csd {G : Type} [Group G] (H : Subgroup G) : ℚ :=
  (Nat.card {r : Subgroup G × Subgroup G // r.1 ≤ H ∧ IsCyclic r.1 ∧ IsCyclic r.2 ∧
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)} : ℚ) /
  ((Nat.card {X : Subgroup H // IsCyclic X} : ℚ) * Nat.card {Y : Subgroup G // IsCyclic Y})

/-- No finite group has exactly two relative cyclic subgroup commutativity degrees. -/
theorem answer (G : Type) [Group G] [Finite G] :
    (Set.range (csd (G:=G))).ncard ≠ 2 := by
  sorry

/-- Any two cyclic subgroups that fail to permute guarantee a proper subgroup
whose relative cyclic degree differs from one and from that of the whole group. -/
theorem third_value (G : Type) [Group G] [Finite G]
    (A B : Subgroup G) (ca : IsCyclic A) (cb : IsCyclic B)
    (hf : (A : Set G) * (B : Set G) ≠ (B : Set G) * (A : Set G)) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ csd H ≠ 1 ∧ csd H ≠ csd (⊤ : Subgroup G) := by
  sorry

end Gap
