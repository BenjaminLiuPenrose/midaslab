module

public import PTProof.Scale

@[expose] public section

/-! The even-input scaling estimate is strict for multipliers with an odd prime factor. -/

namespace PT

private theorem prime_scale_strict {m s p : ℕ} (he : 2 ∣ m) (h : Total m s)
    (hp : p.Prime) (hp2 : p ≠ 2) : ∃ t, Total (p*m) t ∧ t+1 < p*(s+1) := by
  have hpl := hp.two_le
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    have hm := total_pos_input h
    have hpm : 1 < p*m := by nlinarith
    by_cases h2 : m = 2
    · subst m
      have hu : Total 2 3 := total_step (by decide : 1 < 2) Nat.totient_two total_one
      rw [total_unique h hu]
      obtain ⟨q,hq⟩ := hp.odd_of_ne_two hp2
      obtain ⟨u,ht,hut⟩ := even_total_upper (show 2 ∣ p-1 by omega) (by omega)
      have hf : (p*2).totient = p-1 := by
        have hh : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        rw [Nat.totient_mul_of_prime_of_not_dvd hp hh, Nat.totient_two, mul_one]
      exact ⟨_,total_step hpm hf ht,by omega⟩
    have he' := (Nat.totient_even (show 2 < m by omega)).two_dvd
    obtain ⟨u,hu⟩ := exists_even_total he' (Nat.totient_pos.mpr hm)
    rw [total_unique h (total_step (by omega) rfl hu), add_assoc m, mul_add]
    by_cases hd : p ∣ m
    · obtain ⟨t,ht,hlt⟩ := ih _ (Nat.totient_lt m (by omega)) he' hu
      refine ⟨_,total_step hpm (Nat.totient_mul_of_dvd hd) ht,?_⟩
      rw [add_assoc]
      exact Nat.add_lt_add_left hlt _
    · obtain ⟨t,ht,hle⟩ := total_scale he' hu (p-1) (by omega)
      refine ⟨_,total_step hpm (Nat.totient_mul_of_prime_of_not_dvd hp hd) ht,?_⟩
      rw [add_assoc]
      exact Nat.add_lt_add_left
        (hle.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))) _

/-- Equality in the scaling estimate holds precisely for powers of two. -/
theorem total_scale_iff {m s d t : ℕ} (he : 2 ∣ m) (h : Total m s)
    (hd : 0 < d) (ht : Total (d*m) t) :
    t+1 = d*(s+1) ↔ ∃ k : ℕ, d = 2^k := by
  constructor
  · intro heq
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hd.ne' ?_⟩
    intro p hp hpd
    by_contra hp2
    obtain ⟨a,rfl⟩ := hpd
    have ha := (Nat.mul_pos_iff_of_pos_left hp.pos).mp hd
    obtain ⟨u,hu,hle⟩ := total_scale he h a ha
    obtain ⟨v,hv,hlt⟩ := prime_scale_strict (dvd_mul_of_dvd_right he _) hu hp hp2
    rw [mul_assoc] at ht heq
    rw [total_unique ht hv] at heq
    exact (hlt.trans_le (Nat.mul_le_mul_left p hle)).ne heq
  · rintro ⟨k,rfl⟩
    obtain ⟨u,hu,hue⟩ := total_pow_two_scale he h k
    rwa [total_unique ht hu]

end PT
