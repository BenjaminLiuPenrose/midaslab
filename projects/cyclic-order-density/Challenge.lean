module

public import Mathlib

/-!
# Density of the proportion of cyclic subgroups of order 1 or n

For every integer n > 2, the proportion of cyclic subgroups of order 1 or n among all cyclic
subgroups of a finite group takes values dense in [0,1] as the group varies. This answers an
open problem of Chhajer and Sharma (2026), who proved the case n = 2.

Source of the question: Finite groups with mostly involuted cyclic subgroups, Vaibhav Chhajer, Palash Sharma,
https://doi.org/10.1007/s13226-026-01029-y

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology
variable {G : Type} [Group G] [Finite G]

/-- The cyclic subgroups of `G`, including the trivial subgroup. -/
abbrev Cyc (G : Type*) [Group G] := {H : Subgroup G // IsCyclic H}

/-- The fraction of cyclic subgroups of `G` whose order is `1` or `n`. -/
def beta (n : ℕ) (G : Type) [Group G] : ℝ :=
  (Nat.card {H : Cyc G // Nat.card H.val = 1 ∨ Nat.card H.val = n} : ℝ) / Nat.card (Cyc G)

/-- All values of `beta n` on finite groups. -/
def values (n : ℕ) : Set ℝ :=
  {x | ∃ (G : Type) (_ : Group G) (_ : Finite G), x = beta n G}
end OrderDensity
end
end

section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

/-- For every integer `n > 2` the fractions are dense in the unit interval. This answers the
final open problem of Chhajer and Sharma (2026). Both endpoints belong to the closure. -/
theorem density {n : ℕ} (hn : 2 < n) : closure (values n) = Set.Icc (0 : ℝ) 1 := by
  sorry
end OrderDensity
end
end
