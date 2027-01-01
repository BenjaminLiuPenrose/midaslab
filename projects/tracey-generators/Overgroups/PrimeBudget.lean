module

public import Overgroups.Obstructions

@[expose] public section

namespace Overgroups
open Finset

/-- Each nontrivial divisor of a power of s consumes at least one of the
prime factors of the initial value supported on the primes dividing s. -/
theorem prime_budget {s t b r : ℕ} (hs : 0 < s) (f : ℕ → ℕ) (hf : 0 < f 0)
    (hb : ∀ p, (f 0).factorization p ≤ b)
    (step : ∀ i, i < r → ∃ d : ℕ, 1 < d ∧ d ∣ s^t ∧ f i = d * f (i+1)) :
    r ≤ s.primeFactors.card * b := by
  let cost (a : ℕ) := ∑ p ∈ s.primeFactors, a.factorization p
  have rem (i : ℕ) (hi : i ≤ r) : 0 < f i ∧ i + cost (f i) ≤ cost (f 0) := by
    induction i with
    | zero => exact ⟨hf, by simp⟩
    | succ i ih =>
      obtain ⟨hfi, hbound⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨d, hd, hdvd, heq⟩ := step i hi
      have hd0 : d ≠ 0 := by omega
      have hnext : f (i + 1) ≠ 0 := fun h => hfi.ne' (by rw [heq, h, mul_zero])
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd.ne'
      have hmem := Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow (hpd.trans hdvd), hs.ne'⟩
      have hpos : 0 < cost d :=
        (hp.factorization_pos_of_dvd hd0 hpd).trans_le
          (single_le_sum (f := fun q => d.factorization q) (fun _ _ => Nat.zero_le _) hmem)
      have hcost : cost (f i) = cost d + cost (f (i + 1)) := by
        simp only [cost, heq, Nat.factorization_mul hd0 hnext, Finsupp.add_apply, sum_add_distrib]
      exact ⟨Nat.pos_of_ne_zero hnext, by omega⟩
  calc
    r ≤ r + cost (f r) := Nat.le_add_right _ _
    _ ≤ cost (f 0) := (rem r le_rfl).2
    _ ≤ ∑ _p ∈ s.primeFactors, b := sum_le_sum fun p _ => hb p
    _ = s.primeFactors.card * b := by simp

end Overgroups
