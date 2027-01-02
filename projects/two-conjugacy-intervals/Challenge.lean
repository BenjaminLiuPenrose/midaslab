module

public import Mathlib

/-!
# Two intervals covering the poset of subgroup classes

Consider finite groups with proper nontrivial subgroups M and N such that every subgroup is
conjugate into M or contains a conjugate of N. A finite group has this property if and only if,
for some prime p, a nontrivial maximal subgroup M of p-power index and a subgroup N of order p
in a Sylow p-subgroup pass an explicit test on stabilizers of sets of cosets. The same
stabilizers recover the maximal subgroups containing no conjugate of N. This gives a recognition
criterion for an open problem of Tărnăuceanu (2019).

Source of the question: Breaking points in the poset of conjugacy classes of subgroups of a finite group, Marius Tărnăuceanu,
https://doi.org/10.21136/CMJ.2019.0066-18

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
namespace TwoIntervals
open Subgroup MulAction
open scoped Pointwise
variable {G : Type*} [Group G] {X Y Z M N P : Subgroup G}

/-- Some conjugate of `X` lies in `Y`. This is the order on conjugacy classes of subgroups. -/
def Below (X Y : Subgroup G) : Prop :=
  ∃ g : G, ∀ x ∈ X, g * x * g⁻¹ ∈ Y

/-- Every subgroup is conjugate into `M` or contains a conjugate of `N`. -/
def Covers (M N : Subgroup G) : Prop :=
  ∀ X : Subgroup G, Below X M ∨ Below N X

/-- The class in Tărnăuceanu's question: the poset of conjugacy classes is the union of a lower
interval and an upper interval with proper nontrivial endpoints. -/
def InClass (G : Type*) [Group G] : Prop :=
  ∃ M N : Subgroup G, M ≠ ⊥ ∧ M ≠ ⊤ ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ Covers M N
end TwoIntervals
end

section
namespace TwoIntervals
open Subgroup MulAction
open scoped Pointwise
variable {G : Type*} [Group G] {X M N P : Subgroup G} {p : ℕ}

/-- `P` is maximal among the subgroups of `S` that contain no conjugate of `N`. -/
def Frontier (S : Sylow p G) (N P : Subgroup G) : Prop :=
  Maximal (fun Q : Subgroup G => Q ≤ S.toSubgroup ∧ ¬ Below N Q) P

/-- The permutation test. For each frontier subgroup `P`, the stabilizer of every set of cosets
of `P` whose size divides the group order and is prime to `p` fixes a coset of `M`. -/
def Passes (S : Sylow p G) (M N : Subgroup G) : Prop :=
  ∀ P : Subgroup G, Frontier S N P →
    ∀ T : Set (G ⧸ P), Nat.card T ∣ Nat.card G → ¬ p ∣ Nat.card T →
      ∃ z : G ⧸ M, stabilizer G T ≤ stabilizer G z
end TwoIntervals
end

section
namespace TwoIntervals
open Subgroup MulAction
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G] {p : ℕ} {N M : Subgroup G}

/-- Tărnăuceanu (2019), final open problem. A finite group belongs to the class exactly when
some nontrivial maximal subgroup of prime-power index passes the permutation test with a
subgroup of prime order in a Sylow subgroup. Any Sylow subgroup at that prime may be used. -/
theorem classification :
    InClass G ↔ ∃ (p : ℕ) (M : Subgroup G), p.Prime ∧ M ≠ ⊥ ∧ IsCoatom M ∧
      (∃ a : ℕ, M.index = p ^ a) ∧ ∀ S : Sylow p G, ∃ N : Subgroup G,
        N ≤ S.toSubgroup ∧ N ≠ ⊤ ∧ Nat.card N = p ∧ Passes S M N := by
  sorry

/-- The set stabilizers used in the permutation test. -/
def Produced (S : Sylow p G) (N X : Subgroup G) : Prop :=
  ∃ P : Subgroup G, Frontier S N P ∧ ∃ T : Set (G ⧸ P),
    Nat.card T ∣ Nat.card G ∧ ¬ p ∣ Nat.card T ∧ X = stabilizer G T

/-- For a `p`-subgroup `N`, the maximal subgroups containing no conjugate of `N` are exactly the
maximal members of the family of set stabilizers. -/
theorem maximal_avoiding [Fact p.Prime] (S : Sylow p G) (hn : IsPGroup p N)
    (X : Subgroup G) :
    Maximal (fun Y => ¬ Below N Y) X ↔ Maximal (Produced S N) X := by
  sorry
end TwoIntervals
end
