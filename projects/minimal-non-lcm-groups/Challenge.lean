module

public import Mathlib

/-!
# The structure of minimal non-LCM p-groups

A finite group is an LCM-group if the order of x^k y divides the least common multiple of the
orders of x^k and y for all x, y and k. A finite p-group is minimal non-LCM, meaning that it is
not LCM but all its proper subgroups are, if and only if it has the following structure for some
positive k. Its Frattini quotient has order p^2, its Frattini subgroup is an LCM-group of
exponent p^k, and each maximal subgroup has a single element order outside the Frattini
subgroup, equal to p^k or p^(k+1), with at least two maximal subgroups of the lower order and at
least one of the higher. The integer k is unique. This answers a question of Lazorec (2026).

Source of the question: On some problems regarding LCM-groups, Mihai-Silviu Lazorec,
https://doi.org/10.1080/00927872.2026.2747763

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

/-- The order of `x^k * y` divides the least common multiple of the orders of `x^k` and `y`, for
all natural `k` and all `y`. -/
def Good {G : Type} [Group G] (x : G) : Prop :=
  ∀ (k : ℕ) (y : G), orderOf (x^k * y) ∣ (orderOf (x^k)).lcm (orderOf y)

/-- `G` is an LCM-group: every element satisfies the divisibility condition. -/
def LCM (G : Type) [Group G] : Prop := ∀ x : G, Good x
end LCMBound
end
end

section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}

/-- `G` is not an LCM-group but all its proper subgroups are. -/
def Minimal (G : Type) [Group G] : Prop :=
  ¬ LCM G ∧ ∀ M : Subgroup G, M ≠ ⊤ → LCM M

/-- All elements of `M` outside the Frattini subgroup have order `d`. -/
def Line (M : Subgroup G) (d : ℕ) : Prop :=
  ∀ z ∈ M, z ∉ frattini G → orderOf z = d

/-- The Frattini quotient has order `p²`. The Frattini subgroup is an LCM-group with exponent
dividing `p^k`. Each maximal subgroup has a single order, `p^k` or `p^(k+1)`, outside the
Frattini subgroup. At least two maximal subgroups have the lower order, and some element has the
higher order. -/
structure Pattern (p : ℕ) (G : Type) [Group G] (k : ℕ) : Prop where
  rank_two : (frattini G).index = p^2
  inside : LCM (frattini G)
  bound : ∀ z ∈ frattini G, z^(p^k) = 1
  layers : ∀ M : Subgroup G, IsCoatom M → Line M (p^k) ∨ Line M (p^(k+1))
  two : ∃ A B : Subgroup G, IsCoatom A ∧ IsCoatom B ∧ A ≠ B ∧ Line A (p^k) ∧ Line B (p^k)
  high : ∃ z : G, orderOf z = p^(k+1)
end LCMBound
end
end

section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

/-- Lazorec (2026), Question 2.5. A finite `p`-group is a minimal non-LCM-group, with minimality
among proper subgroups, exactly when it has the stated order pattern for some positive `k`. -/
theorem characterization {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hg : IsPGroup p G) : Minimal G ↔ ∃ k : ℕ, 0 < k ∧ Pattern p G k := by
  sorry

/-- The integer `k` in the pattern is determined by the group. -/
theorem unique_height {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hg : IsPGroup p G) {k l : ℕ} (hk : Pattern p G k) (hl : Pattern p G l) : k = l := by
  sorry
end LCMBound
end
end
