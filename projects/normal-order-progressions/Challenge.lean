module

public import Mathlib

/-!
# Orders of proper normal subgroups in arithmetic progression

For a nontrivial finite group, the set of orders of proper normal subgroups is an arithmetic
progression if and only if any two distinct intermediate normal subgroups are complementary
direct factors and intermediate orders a < b satisfy b = 2a − 1. In particular the progression
has at most three terms. The trivial subgroup counts as proper, and progressions with one or two
terms are allowed. This answers an open problem of Tărnăuceanu (2022).

Source of the question: Arithmetic progressions in finite groups, Marius Tărnăuceanu,
https://doi.org/10.1142/S1793557122500966

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
open Subgroup
namespace NormalAP
variable {G : Type*} [Group G] [Finite G]

/-- `m` is the order of a proper normal subgroup. -/
def Occurs (G : Type*) [Group G] (m : ℕ) : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊤ ∧ Nat.card H = m

/-- The set of orders of proper normal subgroups is a nonempty finite arithmetic progression `1,
1+d, ..., 1+kd` with positive difference. One and two terms are allowed. -/
def Progression (G : Type*) [Group G] : Prop :=
  ∃ d k : ℕ, 0 < d ∧ ∀ m, Occurs G m ↔ ∃ i ≤ k, m = 1+i*d
end NormalAP
end

section
open Subgroup
namespace NormalAP
variable {G : Type*} [Group G] [Finite G]

/-- The normal subgroups other than the trivial subgroup and the whole group. -/
abbrev Mid (G : Type*) [Group G] :=
  {A : Subgroup G // A.Normal ∧ A ≠ ⊤ ∧ 1 < Nat.card A}

/-- Any two distinct intermediate normal subgroups are complements, and if their orders `a < b`
differ then `b = 2a - 1`. -/
def Shape (G : Type*) [Group G] : Prop :=
  (∀ A B : Mid G, A ≠ B → IsCompl A.val B.val) ∧
  (∀ A B : Mid G, Nat.card A.val < Nat.card B.val →
    2 * Nat.card A.val = Nat.card B.val + 1)
end NormalAP
end

section
open Subgroup
namespace NormalAP
variable {G : Type*} [Group G] [Finite G]

/-- Tărnăuceanu (2022), open problem. The orders of proper normal subgroups of a nontrivial
finite group form an arithmetic progression exactly under the two stated conditions. -/
theorem classification [Nontrivial G] : Progression G ↔ Shape G := by
  sorry

/-- The same classification without assuming that the group is nontrivial. The trivial group has
no proper subgroup, and the empty set is not counted as a progression. -/
theorem all_groups : Progression G ↔ Nontrivial G ∧ Shape G := by
  sorry
end NormalAP
end
