module

public import Mathlib

@[expose] public section

/-!
For an abelian group C of exponent e, write e = d t with t = gcd(e,n).
The nth powers in C are precisely the t-th powers by Bézout's identity.
The image after killing n-torsion has exponent dividing d.
-/

namespace AC

theorem power_parameters {A C : Type} [CommGroup A] [Finite A] [CommGroup C] [Finite C]
    (f : C →* A) (n : ℕ) (hn : 0 < n) (hf : ∀ c : C, f c = 1 ↔ c^n = 1) :
    ∃ (d t : ℕ) (w : C), (∀ c : C, c^(d*t) = 1) ∧ t ∣ n ∧ orderOf (w^d) = t ∧
      (∀ c : C, ∃ b : C, b^n = c^t) ∧ (2 ∣ Nat.card f.range → 2 ∣ d) ∧
      (Odd (Nat.card C) → Odd t) := by
  let e := Monoid.exponent C
  let t := e.gcd n
  let d := e / t
  have ht : t ∣ e := Nat.gcd_dvd_left e n
  have htn : t ∣ n := Nat.gcd_dvd_right e n
  have hdt : d * t = e := Nat.div_mul_cancel ht
  have hpow (c : C) : c ^ (d * t) = 1 := by rw [hdt]; exact Monoid.pow_exponent_eq_one c
  obtain ⟨w, hw⟩ : ∃ w : C, orderOf w = e :=
    Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite
  refine ⟨d, t, w, hpow, htn, ?_, ?_, ?_, ?_⟩
  · have htpos : 0 < t := Nat.gcd_pos_of_pos_right e hn
    have hdpos : 0 < d := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite) ht) htpos
    have hd : d ∣ orderOf w := ⟨t, hw.trans hdt.symm⟩
    rw [orderOf_pow_of_dvd hdpos.ne' hd, hw, ← hdt, Nat.mul_div_cancel_left _ hdpos]
  · intro c
    refine ⟨c ^ e.gcdB n, ?_⟩
    rw [← zpow_natCast c t, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_natCast,
      show c ^ e = 1 from Monoid.pow_exponent_eq_one _, one_zpow, one_mul,
      mul_comm (n : ℤ), zpow_mul, zpow_natCast]
  · intro h
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 2 h
    rw [← hy, orderOf_dvd_iff_pow_eq_one]
    obtain ⟨c, rfl⟩ := f.rangeRestrict_surjective y
    apply Subtype.ext
    change f c ^ d = 1
    rw [← map_pow, hf]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one (show (c^d)^t = 1 by rw [← pow_mul, hpow])).trans htn)
  · intro h
    exact h.of_dvd_nat (ht.trans ((dvd_of_eq hw.symm).trans (orderOf_dvd_natCard w)))

end AC
