module
public import Mathlib
open Filter Finset Topology
namespace CycReal

public theorem large_primes {D : ℕ} (hd : 0 < D) (B : ℝ) :
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ 7 < q ∧ (q : ZMod D) = -1) ∧
      B < ∑ q ∈ s, 1 / (q : ℝ) := by
  have : NeZero D := ⟨hd.ne'⟩
  let a := (-1 : ZMod D).val
  have ae : (a : ZMod D) = -1 := ZMod.natCast_zmod_val _
  have ca : a.Coprime D := (ZMod.isUnit_iff_coprime _ _).mp (by rw [ae]; simp)
  let P (n : ℕ) := (Ioc 0 (16^n)).filter (fun q : ℕ => q.Prime ∧ q ≡ a [MOD D])
  let A (n : ℕ) := ((P n).card : ℝ)
  let T (n : ℕ) := ∑ p ∈ P n, 1 / (p : ℝ)
  let c : ℝ := (D.totient : ℝ)⁻¹ / Real.log 16
  have hl : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have ht := Nat.totient_pos.mpr hd
  have cp : 0 < c := by unfold c; positivity
  have limit : Tendsto (fun n : ℕ => A n * n / (16:ℝ)^n) atTop (𝓝 c) := by
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ca).comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 16)))
    apply (h.div_const (Real.log 16)).congr'
    filter_upwards with n
    simp only [Function.comp_apply, Nat.floor_natCast]
    simp only [Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, A, P]
    field_simp
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((limit.eventually_const_le (show c/2 < c by linarith)).and
    (limit.eventually_lt_const (show c < 2*c by linarith))).and (eventually_ge_atTop 1))
  have sub {n m : ℕ} (h : n ≤ m) : P n ⊆ P m := by
    intro p hp
    simp only [P,mem_filter,mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans (Nat.pow_le_pow_right (by decide) h)⟩,hp.2⟩
  have step (n : ℕ) (hn : N ≤ n) : c/4 * (1/((n:ℝ)+1)) ≤ T (n+1) - T n := by
    have inc := sub (Nat.le_succ n)
    have upper := (div_lt_iff₀ (by positivity : (0:ℝ) < 16^n)).mp (hN n hn).1.2
    have lower := (le_div_iff₀ (by positivity : (0:ℝ) < 16^(n+1))).mp
      (hN (n+1) (by omega)).1.1
    rw [pow_succ,Nat.cast_add,Nat.cast_one] at lower
    have an : A n ≤ A n * n := le_mul_of_one_le_right (by unfold A; positivity)
      (by exact_mod_cast (hN n hn).2)
    have lb : c/4 * (1/((n:ℝ)+1)) ≤ (A (n+1)-A n)*(1/16^(n+1)) := by
      rw [pow_succ]
      field_simp
      nlinarith
    unfold T
    rw [← sum_sdiff inc, add_sub_cancel_right]
    refine lb.trans ?_
    have eq : A (n+1)-A n = ((P (n+1) \ P n).card : ℝ) := by
      rw [card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc)]
    rw [eq, ← nsmul_eq_mul]
    apply card_nsmul_le_sum
    intro p hp
    have hn' := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1)
    exact one_div_le_one_div_of_le (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)
  let H (n : ℕ) := ∑ i ∈ range n, 1/((i:ℝ)+1)
  have lb (n : ℕ) (h : N ≤ n) : c/4*(H n-H N) ≤ T n - T N := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have he : H (n+1) = H n + 1/((n:ℝ)+1) := sum_range_succ _ _
      rw [he]
      linarith [step n hn]
  obtain ⟨n, hn, hh⟩ := ((eventually_ge_atTop N).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (H N + B / (c/4))))).exists
  refine ⟨P n \ P N, ?_, ?_⟩
  · intro q hq
    obtain ⟨hq,hnq⟩ := mem_sdiff.mp hq
    obtain ⟨iq,pq,eq⟩ := mem_filter.mp hq
    refine ⟨pq,?_,((ZMod.natCast_eq_natCast_iff _ _ _).mpr eq).trans ae⟩
    by_contra! h7
    apply hnq
    have le := Nat.pow_le_pow_right (n := 16) (by decide) (hN N le_rfl).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pq.pos,by omega⟩,pq,eq⟩
  · have l := lb n hn
    change H N + B / (c/4) < H n at hh
    have h := (div_lt_iff₀ (by positivity : 0<c/4)).mp (show B/(c/4) < H n-H N by linarith)
    unfold T at l
    rw [← sum_sdiff (sub hn)] at l
    linarith

end CycReal
