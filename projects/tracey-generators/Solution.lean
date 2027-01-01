module

public import Overgroups.Solvable
public import Overgroups.Sharp
public import Overgroups.Obstructions
public import Overgroups.PrimePower
public import Overgroups.Cohomology
public import Overgroups.ReductionToCrowns
public import Mathlib.GroupTheory.Rank

@[expose] public section

/-!
Arithmetic bounds on subgroup intervals.

Each statement counts both endpoints. The general quarter bound takes
Tracey's published theorem as an argument. The other statements have
no such dependency. All estimates use integer powers.
-/
namespace IntervalBounds
open Overgroups
open scoped ArithmeticFunction.Omega

variable {G : Type} [Group G] [Finite G]

/-- The displayed exponent in Guerra–Mastrogiacomo–Spiga, Conjecture 1.3. -/
theorem printed (H : Subgroup G) : Nat.card (Set.Ici H) ≤ H.index ^ Ω H.index := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  exact printed_bound H

/-- The stronger question on page 2 of Palcoux–Spiga, given Tracey's Theorem 1.1. -/
theorem general_of_tracey (T : Tracey) (H : Subgroup G) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (Ω H.index + 13) := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  exact quarter_of_tracey T H

/-- No restriction on the index. -/
theorem solvable [Group.IsSolvable G] (H : Subgroup G) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (Ω H.index + 13) := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  exact quarter_solvable H

/-- No restriction on the group. -/
theorem four_primes (H : Subgroup G) (h : H.index.primeFactors.card ≤ 4) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (Ω H.index + 13) := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  exact quarter_four_primes H h

/-- The coefficient of Ω cannot be decreased uniformly. -/
theorem sharp_examples (m : ℕ) :
    let H : Subgroup (SharpGroup m) := ⊥
    H.index = 2 ^ (2*m) ∧ H.index ^ Ω H.index ≤ Nat.card (Set.Ici H) ^ 4 := by
  exact ⟨Subgroup.index_bot.trans (sharp_example m).1, sharp_quarter m⟩

end IntervalBounds

namespace TraceyGenerators
open Overgroups Subgroup

variable {X : Type} [Finite X] [Nonempty X] (M : Subgroup (Equiv.Perm X))

/-- A minimally transitive solvable group itself admits the bounded generating tuple. -/
theorem solvable [Group.IsSolvable M] (hm : Minimal TransitiveOn M)
    (b : ℕ) (hb : ∀ p, (Nat.card X).factorization p ≤ b) :
    ∃ g : Fin (b + 1) → Equiv.Perm X, closure (Set.range g) = M :=
  tracey_solvable X M hm b hb

theorem prime_power (hm : Minimal TransitiveOn M)
    {p a : ℕ} (hp : p.Prime) (h : Nat.card X = p^a) :
    ∃ g : Fin (a + 1) → Equiv.Perm X, closure (Set.range g) = M :=
  tracey_prime_power_degree M hm hp h

/-- The two hypotheses are outstanding mathematical inputs. -/
theorem conditional (coh : ComplementClassBound) (na : NonabelianGeneration) : Tracey :=
  tracey_of_obstructions coh na

/-- The same conditional theorem with the first input expressed using group cohomology. -/
theorem conditional_h1 (bound : FaithfulH1Bound) (na : NonabelianGeneration) : Tracey :=
  tracey_of_h1 bound na

/-- Maximum prime exponent in the degree, taken as zero in degree one. -/
def mu (n : ℕ) := n.primeFactors.sup n.factorization

private theorem le_mu (p : ℕ) : (Nat.card X).factorization p ≤ mu (Nat.card X) := by
  by_cases h : p ∈ (Nat.card X).primeFactors
  · exact Finset.le_sup (f := (Nat.card X).factorization) h
  rw [outside_zero Nat.card_pos.ne' h]
  exact Nat.zero_le _

omit [Nonempty X] in
private theorem rank_of_tuple {k : ℕ}
    (h : ∃ g : Fin k → Equiv.Perm X, closure (Set.range g) = M) : Group.rank M ≤ k := by
  obtain ⟨g,hg⟩ := h
  rw [← Subgroup.rank_congr hg]
  exact (rank_closure_finite_le_nat_card _).trans
    ((Nat.card_le_card_of_surjective (Set.rangeFactorization g)
      Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _))

theorem solvable_rank [Group.IsSolvable M] (hm : Minimal TransitiveOn M) :
    Group.rank M ≤ mu (Nat.card X) + 1 :=
  rank_of_tuple M (solvable M hm _ le_mu)

theorem prime_power_rank (hm : Minimal TransitiveOn M)
    {p a : ℕ} (hp : p.Prime) (h : Nat.card X = p^a) :
    Group.rank M ≤ a + 1 :=
  rank_of_tuple M (prime_power M hm hp h)

/-- Tracey's full statement in rank form, conditional on four group-theoretic inputs. -/
theorem rank_of_crowns (h1 : FaithfulH1Bound) (st : CriticalCrowns) (sizes : SimpleSizes)
    (gen : CrownGeneration) (hm : Minimal TransitiveOn M) :
    Group.rank M ≤ mu (Nat.card X) + 1 :=
  rank_of_tuple M (tracey_of_crowns h1 st sizes gen X M hm _ le_mu)

end TraceyGenerators
