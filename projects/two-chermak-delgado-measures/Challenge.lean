module

public import Mathlib

/-!
# Prime-power orders with exactly two Chermak–Delgado measures

The Chermak–Delgado measure of a subgroup H of a finite group G is the order of H times the
order of its centralizer. For a prime p and a positive integer n, some group of order p^n has
exactly two values of this measure if and only if n is odd. The construction for odd n was
known. The exclusion of even n completes the answer to a question of Tărnăuceanu (2020).

Source of the question: Finite groups with a certain number of values of the Chermak–Delgado measure, Marius Tărnăuceanu,
https://doi.org/10.1142/S0219498820500887

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
open Subgroup
namespace CD
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

/-- The Chermak–Delgado measure of `H`, the order of `H` times the order of its centralizer. -/
noncomputable def measure (H : Subgroup G) : ℕ :=
  Nat.card H * Nat.card (centralizer (H : Set G))

/-- The measure takes exactly two values on the subgroups of `G`. -/
def Two (G : Type*) [Group G] : Prop :=
  (Set.range (measure (G := G))).ncard = 2
end CD
end

section
namespace CD

/-- Tărnăuceanu (2020), Problem 1. For a prime `p` and positive `n`, some group of order `p^n`
has exactly two Chermak–Delgado measures exactly when `n` is odd. The odd exponents were already
known. -/
theorem orders (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = p ^ n ∧ Two G) ↔ Odd n := by
  sorry
end CD
end
