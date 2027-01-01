module

public import PTProof.Chain

@[expose] public section

/-!
# Scaling sums along the totient trajectory

For even m, adjoining a factor d increases the sum plus one by at most a
factor d. Powers of two give equality.
-/

namespace PT

theorem total_pos_input {m s : ℕ} (h : Total m s) : 0 < m := by
  by_contra! h0
  obtain ⟨k,hk,-⟩ := h
  rw [Nat.eq_zero_of_le_zero h0, Function.iterate_fixed Nat.totient_zero] at hk
  contradiction

private theorem total_two : Total 2 3 :=
  total_step (by decide : 1 < 2) Nat.totient_two total_one

/-- Every prime factor of the multiplier increases the totient by at most
its own value. -/
private theorem phi_upper (m d : ℕ) (hd : 0 < d) :
    (d*m).totient ≤ d * m.totient := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases he : d = 1
    · simp [he]
    obtain ⟨p,hp,e,rfl⟩ := Nat.exists_prime_and_dvd he
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have he' : e < p * e := by nlinarith [hp.one_lt]
    rw [mul_assoc, mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left p (ih e he' he0))
    by_cases h : p ∣ e * m
    · exact le_of_eq (Nat.totient_mul_of_dvd h)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem even_total_upper {m : ℕ} (he : 2 ∣ m) (hm : 0 < m) :
    ∃ s, Total m s ∧ s+1 ≤ 2*m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 2
    · subst m
      exact ⟨3, total_two, le_rfl⟩
    have h2 : 2 < m := by omega
    obtain ⟨s,hs,hu⟩ := ih _ (Nat.totient_lt m (by omega))
      (Nat.totient_even h2).two_dvd (Nat.totient_pos.mpr hm)
    refine ⟨m+s, total_step (by omega) rfl hs, ?_⟩
    have hhalf : 2*m.totient ≤ m := by
      obtain ⟨k,rfl⟩ := he
      have hx := phi_upper 2 k (by omega)
      rw [mul_comm k, Nat.totient_two, mul_one] at hx
      exact Nat.mul_le_mul_left 2 hx
    omega

theorem exists_even_total {m : ℕ} (he : 2 ∣ m) (hm : 0 < m) : ∃ s, Total m s := by
  obtain ⟨s,hs,-⟩ := even_total_upper he hm
  exact ⟨s,hs⟩

theorem total_double {m s : ℕ} (he : 2 ∣ m) (h : Total m s) :
    Total (2*m) (2*s+1) := by
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    have hm := total_pos_input h
    by_cases h2 : m = 2
    · subst m
      rw [total_unique h total_two]
      exact total_two_pow 2
    have h2' : 2 < m := by omega
    have he' := (Nat.totient_even h2').two_dvd
    obtain ⟨u,hu,-⟩ := even_total_upper he' (Nat.totient_pos.mpr hm)
    have heq := total_unique h (total_step (by omega) rfl hu)
    have h₂ := ih _ (Nat.totient_lt m (by omega)) he' hu
    rw [show 2*s+1 = 2*m+(2*u+1) by omega]
    exact total_step (by omega) (Nat.totient_mul_of_dvd he) h₂

/-- Every power of two gives equality in the scaling estimate. -/
theorem total_pow_two_scale {m s : ℕ} (he : 2 ∣ m) (h : Total m s) (k : ℕ) :
    ∃ t, Total (2^k*m) t ∧ t+1 = 2^k*(s+1) := by
  induction k with
  | zero => simpa using show ∃ t, Total m t ∧ t+1 = s+1 from ⟨s,h,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu,heq⟩ := ih
    rw [pow_succ', mul_assoc, mul_assoc, ← heq]
    exact ⟨_, total_double (dvd_mul_of_dvd_right he _) hu, by omega⟩

theorem total_scale {m s : ℕ} (he : 2 ∣ m) (h : Total m s) (d : ℕ) (hd : 0 < d) :
    ∃ t, Total (d*m) t ∧ t+1 ≤ d*(s+1) := by
  induction m using Nat.strong_induction_on generalizing s d with
  | ind m ih =>
    have hm := total_pos_input h
    by_cases h2 : m = 2
    · subst m
      rw [total_unique h total_two]
      obtain ⟨t,ht,hu⟩ := even_total_upper (Nat.dvd_mul_left 2 d) (by omega)
      exact ⟨t,ht,by omega⟩
    have h2' : 2 < m := by omega
    have he' := (Nat.totient_even h2').two_dvd
    have hp := Nat.totient_pos.mpr hm
    obtain ⟨u,hu,-⟩ := even_total_upper he' hp
    have heq := total_unique h (total_step (by omega) rfl hu)
    obtain ⟨a,ha⟩ := Nat.totient_dvd_of_dvd (Nat.dvd_mul_left m d)
    have ha0 : 0 < a := (Nat.mul_pos_iff_of_pos_left hp).mp
      (ha ▸ (Nat.totient_pos.mpr (Nat.mul_pos hd hm)))
    have had : a ≤ d := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [← ha,mul_comm _ d]
      exact phi_upper m d hd
    obtain ⟨t,ht,hut⟩ := ih _ (Nat.totient_lt m (by omega)) he' hu a ha0
    rw [mul_comm m.totient a] at ha
    refine ⟨_,total_step (by nlinarith) ha ht,?_⟩
    rw [heq,add_assoc m, mul_add,add_assoc]
    exact Nat.add_le_add_left (hut.trans (Nat.mul_le_mul_right _ had)) _

end PT
