module

public import Mathlib

@[expose] public section

/-! Independent comparison statements for the generator and subgroup interval bounds. -/

namespace Overgroups

def TransitiveOn {X : Type} (M : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ x y : X, ∃ σ ∈ M, σ x = y

abbrev SharpGroup (m : ℕ) :=
  Multiplicative ((Fin m → ZMod 2) × (Fin m → ZMod 2))

end Overgroups

namespace TraceyGenerators
open Overgroups

variable {X : Type} [Finite X] [Nonempty X] (M : Subgroup (Equiv.Perm X))

def mu (n : ℕ) := n.primeFactors.sup n.factorization

theorem solvable_rank [Group.IsSolvable M] (hm : Minimal TransitiveOn M) :
    Group.rank M ≤ mu (Nat.card X) + 1 := by
  sorry

theorem prime_power_rank (hm : Minimal TransitiveOn M)
    {p a : ℕ} (hp : p.Prime) (h : Nat.card X = p^a) :
    Group.rank M ≤ a + 1 := by
  sorry

end TraceyGenerators

namespace IntervalBounds
open Overgroups
open scoped ArithmeticFunction.Omega

variable {G : Type} [Group G] [Finite G]

theorem printed (H : Subgroup G) : Nat.card (Set.Ici H) ≤ H.index ^ Ω H.index := by
  sorry

theorem solvable [Group.IsSolvable G] (H : Subgroup G) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (Ω H.index + 13) := by
  sorry

theorem four_primes (H : Subgroup G) (h : H.index.primeFactors.card ≤ 4) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (Ω H.index + 13) := by
  sorry

theorem sharp_examples (m : ℕ) :
    let H : Subgroup (SharpGroup m) := ⊥
    H.index = 2 ^ (2*m) ∧ H.index ^ Ω H.index ≤ Nat.card (Set.Ici H) ^ 4 := by
  sorry

end IntervalBounds
