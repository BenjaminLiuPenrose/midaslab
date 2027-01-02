module
public import Mathlib

namespace CycReal

private theorem fixed_point {D b : ℕ} (hd : D ∣ b) (h3 : 3 ∣ D) (c k : ℕ) :
    ∃ x : ℕ, x ≡ b*x^2+c [MOD D*3^k] := by
  induction k with
  | zero =>
    refine ⟨c, ?_⟩
    simp only [pow_zero,mul_one]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd (c^2))).symm.add_right c
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨b*x^2+c, ?_⟩
    apply Nat.ModEq.add_right
    apply Nat.ModEq.of_dvd _ ((hx.pow 2).mul_left' b)
    rw [pow_succ,← mul_assoc, mul_comm _ 3]
    exact Nat.mul_dvd_mul (h3.trans hd) dvd_rfl

public theorem last_prime {A B D : ℕ} (hd : 0 < D) (h3 : 3 ∣ D)
    (hu : A.Coprime D) (h : A ≡ B [MOD D]) (k lo : ℕ) :
    ∃ q > lo, q.Prime ∧ A * (q^2+q+1) ≡ B * q^2 [MOD D*3^k] := by
  let M := D*3^k
  have pos : 0 < M := by unfold M; positivity
  have : NeZero M := ⟨pos.ne'⟩
  have dm : D ∣ M := dvd_mul_right _ _
  have u : IsUnit (A : ZMod M) := (ZMod.isUnit_iff_coprime A M).mpr
    (Nat.coprime_mul_iff_right.mpr ⟨hu,(hu.of_dvd_right h3).pow_right _⟩)
  let b := (((A : ZMod M)⁻¹) * ((B : ZMod M) - A)).val
  have eq : (A : ZMod M) * b = (B : ZMod M) - A := by
    rw [show (b : ZMod M) = _ from ZMod.natCast_zmod_val _, ← mul_assoc,
      ZMod.mul_inv_of_unit _ u, one_mul]
  have div : D ∣ b := by
    have e : A*b+A ≡ B [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [eq,sub_add_cancel]
    have z := (Nat.ModEq.of_dvd dm e).trans h.symm
    apply hu.symm.dvd_of_dvd_mul_left
    simpa using z
  obtain ⟨x,hx⟩ := fixed_point div h3 (M-1) k
  have xeq : (x : ZMod M) = b*x^2-1 := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ M).mpr hx
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub pos, ZMod.natCast_self,
      Nat.cast_one] at e
    exact e.trans (by ring)
  have ux : IsUnit (x : ZMod M) := by
    have e : (x : ZMod D) = -1 := by
      have z := (ZMod.natCast_eq_natCast_iff _ _ D).mpr (Nat.ModEq.of_dvd dm hx)
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff b D).mpr div,
        Nat.cast_sub pos, (ZMod.natCast_eq_zero_iff M D).mpr dm, Nat.cast_one] at z
      simpa using z
    have co := (ZMod.isUnit_iff_coprime x D).mp (by rw [e]; simp)
    exact (ZMod.isUnit_iff_coprime x M).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨co,(co.of_dvd_right h3).pow_right _⟩)
  obtain ⟨q,hq,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod ux lo
  refine ⟨q,hq,hp,(ZMod.natCast_eq_natCast_iff _ _ M).mp ?_⟩
  push_cast
  rw [he]
  linear_combination (A : ZMod M) * xeq + (x : ZMod M)^2 * eq

end CycReal
