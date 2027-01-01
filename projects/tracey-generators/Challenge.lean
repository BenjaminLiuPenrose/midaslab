module

public import Mathlib

@[expose] public section

/-! Independent comparison statements for two unconditional cases of Tracey's Theorem 1.1. -/

namespace Overgroups

def TransitiveOn {X : Type} (M : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ x y : X, ∃ σ ∈ M, σ x = y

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
