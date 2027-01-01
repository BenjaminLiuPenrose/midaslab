module

public import Mathlib

@[expose] public section

/-! Choosing exceptional primes and the cost of recording their Sylow data. -/
namespace Overgroups
open Finset

/-- Number of prime divisors, counted with multiplicity. -/
def bigOmega (n : ℕ) := ∑ p ∈ n.primeFactors, n.factorization p

lemma outside_zero {n p : ℕ} (hn : n ≠ 0) (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_cases hp : p.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => h (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩))
  exact Nat.factorization_eq_zero_of_not_prime n hp

theorem data_cost {n a : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : s ⊆ n.primeFactors)
    (ha : ∀ p ∈ s, n.factorization p ≤ a)
    (d : ℕ → ℕ)
    (hd : ∀ p ∈ s, d p ^ 4 ≤ n ^ 4 * (p ^ (n.factorization p)) ^ (n.factorization p)) :
    (∏ p ∈ s, d p) ^ 4 ≤ n ^ (a + 4*s.card) := by
  have bound : (∏ p ∈ s, p ^ n.factorization p) ≤ n := by
    refine Nat.le_of_dvd (by omega) ?_
    exact (prod_dvd_prod_of_subset s n.primeFactors (fun p => p ^ n.factorization p) hs).trans
      (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn).symm)
  calc
    _ = ∏ p ∈ s, d p ^ 4 := (prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ s, n ^ 4 * (p ^ n.factorization p) ^ a := by
      refine prod_le_prod fun p hp => (hd p hp).trans (Nat.mul_le_mul_left _ ?_)
      have hpos := (Nat.mem_primeFactors.mp (hs hp)).1.pos
      exact Nat.pow_le_pow_right (pow_pos hpos _) (ha p hp)
    _ = n ^ (4*s.card) * (∏ p ∈ s, p ^ n.factorization p) ^ a := by
      rw [prod_mul_distrib, prod_const, ← pow_mul, prod_pow]
    _ ≤ n ^ (4*s.card) * n ^ a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
end Overgroups
