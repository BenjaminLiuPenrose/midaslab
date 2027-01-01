module

public import Mathlib

@[expose] public section

namespace Csd.Family

/-- Increment when the denominator parameter goes up by two. -/
private theorem increment (p d : ℝ) (hp : 2 < p) (hd : p ≤ d) :
    (1 - p * (p - 1) / (d + 2)^2) - (1 - p * (p - 1) / d^2) ≤ 4 / p := by
  have hp0 : 0 < p := by linarith
  have hd0 : 0 < d := hp0.trans_le hd
  have h : p * (p - 1) / d^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < d^2)]
    nlinarith
  calc
    _ = p * (p - 1) / d^2 * (4 * (d + 1) / (d + 2)^2) := by field_simp; ring
    _ ≤ 4 * (d + 1) / (d + 2)^2 := mul_le_of_le_one_left (by positivity) h
    _ ≤ 4 / p := by
      rw [div_le_div_iff₀ (by positivity : 0 < (d + 2)^2) hp0]
      nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ d + 1)]

/-- For each sufficiently large odd prime, the values start within 7/p of zero,
have successive increments at most 4/p, and come arbitrarily close to one. -/
theorem approximate (x ε : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (he : 0 < ε) :
    ∃ p n : ℕ, p.Prime ∧ 2 < p ∧ |(1 - (p : ℝ) * (p - 1) / (p + 2 * (n : ℝ) + 3)^2) - x| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (7 / ε)
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (max 3 N)
  have hp2 : 2 < p := by omega
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  have hsmall : 7 / (p : ℝ) < ε := by
    rw [div_lt_iff₀ hp0, mul_comm]
    exact (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ p)))
  let f (n : ℕ) := 1 - (p : ℝ) * (p - 1) / (p + 2 * (n : ℝ) + 3)^2
  have reach : ∃ n, x < f n + ε := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((p : ℝ) * (p - 1) / ε)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hb : (n : ℝ) ≤ (p + 2 * (n : ℝ) + 3)^2 := by nlinarith
    have h : (p : ℝ) * (p - 1) / (p + 2 * (n : ℝ) + 3)^2 < ε := by
      rw [div_lt_iff₀ (by positivity : 0 < (p + 2 * (n : ℝ) + 3)^2), mul_comm ε]
      exact (div_lt_iff₀ he).mp (hn.trans_le hb)
    exact ⟨n, by unfold f; linarith⟩
  -- Choose the first term strictly above x - ε.
  refine ⟨p, Nat.find reach, prime, hp2, ?_⟩
  change |f (Nat.find reach) - x| < ε
  rw [abs_lt]
  refine ⟨by linarith [Nat.find_spec reach], ?_⟩
  cases hn : Nat.find reach with
  | zero =>
    have hstart : f 0 ≤ 7 / (p : ℝ) := by
      simp only [f, Nat.cast_zero, mul_zero, add_zero]
      field_simp
      nlinarith
    linarith
  | succ n =>
    have hprev : f n + ε ≤ x := le_of_not_gt (Nat.find_min reach (by omega : n < Nat.find reach))
    have hstep : f n.succ - f n ≤ 4 / (p : ℝ) := by
      unfold f
      rw [Nat.cast_succ, show (p : ℝ) + 2 * (n + 1 : ℝ) + 3 = p + 2 * (n : ℝ) + 3 + 2 by ring]
      exact increment _ _ hpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hgap : 4 / (p : ℝ) ≤ 7 / p := div_le_div_of_nonneg_right (by norm_num) hp0.le
    linarith

end Csd.Family
