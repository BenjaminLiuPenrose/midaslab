module

public import Overgroups.Obstructions

@[expose] public section

/-!
# An elementary estimate for nonabelian crown powers

Using all prime divisors of the simple group order suffices. The outer
automorphism estimate needed here is only the cube-root bound.
-/

namespace Overgroups

private theorem cube_growth (r : ℕ) (hr : 6 ≤ r) :
    (2 * (r + 1)) ^ 3 ≤ (2 ^ r) ^ 2 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h := Nat.pow_le_pow_left
      (show 2 * (2 * (r + 1 + 1)) ≤ 3 * (2 * (r + 1)) by omega) 3
    rw [mul_pow, mul_pow 3] at h
    rw [pow_succ 2 r, mul_pow (2 ^ r) 2 2]
    omega

private theorem prime_count_cube {s : ℕ} (hs : 60 ≤ s) :
    (2 * (s.primeFactors.card + 1)) ^ 3 ≤ s ^ 2 := by
  by_cases h : 6 ≤ s.primeFactors.card
  · apply (cube_growth _ h).trans
    apply Nat.pow_le_pow_left
    calc
      2 ^ s.primeFactors.card = ∏ _ ∈ s.primeFactors, 2 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ s.primeFactors, p :=
        Finset.prod_le_prod (fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ s := Nat.le_of_dvd (by omega) s.prod_primeFactors_dvd
  · exact (Nat.pow_le_pow_left (show 2 * (s.primeFactors.card + 1) ≤ 12 by omega) 3).trans
      ((show 12 ^ 3 ≤ 60 ^ 2 by decide).trans (Nat.pow_le_pow_left hs 2))

private theorem scaled_power {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r) :
    r * s ≤ s ^ r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have h : r + 1 ≤ r * s :=
      (show r + 1 ≤ r * 2 by omega).trans (Nat.mul_le_mul_left _ hs)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (h.trans ih)

/-- The numerical inequality with all primes dividing s, assuming o³ ≤ s. -/
theorem numerical_of_cube {s b t k o : ℕ} (hs : 60 ≤ s) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (ho : o ^ 3 ≤ s) (hk : k ≤ s.primeFactors.card * b + 1) :
    90 * k * (t * s ^ t * o) ≤ 53 * (s ^ t) ^ (b + 1) := by
  have hr : 2 * (s.primeFactors.card + 1) * o ≤ s := by
    have hx : (2 * (s.primeFactors.card + 1) * o) ^ 3 ≤ s ^ 3 := by
      rw [mul_pow, pow_succ s 2]
      exact Nat.mul_le_mul (prime_count_cube hs) ho
    exact le_of_not_gt fun h ↦ (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).not_ge hx
  have hk' : k ≤ (s.primeFactors.card + 1) * b := by rw [add_mul, one_mul]; omega
  have htb := scaled_power (show 2 ≤ s by omega) (Nat.mul_pos ht hb)
  calc
    _ ≤ 90 * ((s.primeFactors.card + 1) * b) * (t * s ^ t * o) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk')
    _ = 45 * ((t * b) * (2 * (s.primeFactors.card + 1) * o)) * s ^ t := by ring
    _ ≤ 53 * s ^ (t * b) * s ^ t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
        ((Nat.mul_le_mul_left _ hr).trans htb))
    _ = _ := by rw [pow_mul, mul_assoc, ← pow_succ]

theorem numerical {s b t k o : ℕ} (hs : 60 ≤ s) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (ho : o ^ 4 ≤ s) (hk : k ≤ s.primeFactors.card * b + 1) :
    90 * k * (t * s ^ t * o) ≤ 53 * (s ^ t) ^ (b + 1) := by
  apply numerical_of_cube hs hb ht _ hk
  rcases Nat.eq_zero_or_pos o with h | h
  · simp [h]
  · exact (Nat.pow_le_pow_right h (by decide : 3 ≤ 4)).trans ho

end Overgroups
