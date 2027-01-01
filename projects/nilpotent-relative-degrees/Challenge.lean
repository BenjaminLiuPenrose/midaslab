module

public import Mathlib

@[expose] public section

namespace Rel

open scoped Pointwise Classical
open Finset

variable {G : Type} [Group G]

/-- The relative subgroup commutativity degree, with both lattices represented in G. -/
noncomputable def sd (H : Subgroup G) : ℚ :=
  (Nat.card {r : Subgroup G × Subgroup G // r.1 ≤ H ∧
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)} : ℚ) /
  ((Nat.card (Subgroup H) : ℚ) * Nat.card (Subgroup G))

/-- No finite nilpotent group has exactly two relative subgroup commutativity degrees. -/
theorem answer (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    (Set.range (sd (G:=G))).ncard ≠ 2 := by
  sorry

/-- In particular, no finite p-group has exactly two relative degrees. -/
theorem pgroup_answer (G : Type) [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (h : IsPGroup p G) :
    (Set.range (sd (G:=G))).ncard ≠ 2 := by
  sorry

/-- If some pair fails to permute, a proper subgroup gives a third value,
different from both one and the degree of the whole group. -/
theorem third_value (G : Type) [Group G] [Finite G] [Group.IsNilpotent G]
    (A B : Subgroup G) (hf : (A : Set G) * (B : Set G) ≠ (B : Set G) * (A : Set G)) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ sd H ≠ 1 ∧ sd H ≠ sd (⊤ : Subgroup G) := by
  sorry

end Rel
