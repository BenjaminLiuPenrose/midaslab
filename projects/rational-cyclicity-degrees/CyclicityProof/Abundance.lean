module
public import CyclicityProof.AP
public import CyclicityProof.Lift
open Finset ArithmeticFunction
namespace CycReal

public theorem square_sums {p : ℕ} (hp : p.Prime) :
    sigma 0 (p^2) = 3 ∧ sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_apply_prime_pow hp, sigma_apply_prime_pow hp]
  norm_num [sum_range_succ]
  ring

public theorem away {q : ℕ} (hp : q.Prime) (h : 7 < q) : q.Coprime 42 := by
  rw [show 42 = 2*(3*7) by decide, Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,
    Nat.coprime_primes hp Nat.prime_two,Nat.coprime_primes hp Nat.prime_three,
    Nat.coprime_primes hp (by decide : Nat.Prime 7)]
  omega

private theorem abundance {D : ℕ} (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ 7 < q ∧ (q : ZMod D) = -1) :
    let m := ∏ q ∈ s, q^2
    0 < m ∧ m.Coprime 42 ∧ (m : ZMod D) = 1 ∧ (sigma 1 m : ZMod D) = 1 ∧
      sigma 0 m = 3^s.card ∧
      (m : ℝ)*(1 + ∑ q ∈ s, 1/(q : ℝ)) ≤ (sigma 1 m : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    obtain ⟨hp,h7,he⟩ := hs p (mem_insert_self _ _)
    have t := fun q hq => hs q (mem_insert_of_mem hq)
    let m := ∏ q ∈ s, q^2
    obtain ⟨hm,hc,hm1,hσ,hτ,hb⟩ := ih t
    have co : (p^2).Coprime m := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hp (t q hq).1).mpr (by rintro rfl; contradiction)).pow_right 2
    dsimp only
    rw [prod_insert hps,card_insert_of_notMem hps,sum_insert hps]
    rw [isMultiplicative_sigma.map_mul_of_coprime co, isMultiplicative_sigma.map_mul_of_coprime co,
      (square_sums hp).1,(square_sums hp).2,hτ]
    refine ⟨Nat.mul_pos (by positivity) hm, ((away hp h7).pow_left _).mul_left hc, ?_, ?_,
      by rw [pow_succ,mul_comm], ?_⟩
    · rw [Nat.cast_mul, Nat.cast_pow, he,hm1]; ring
    · push_cast
      rw [he,hσ]; ring
    · let u := ∑ q ∈ s, 1/(q : ℝ)
      have hu : 0 ≤ u := by unfold u; positivity
      have hpm : (0:ℝ) < p := by exact_mod_cast hp.pos
      have hmm : (0:ℝ) < m := by exact_mod_cast hm
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
      change (p:ℝ)^2*m*(1+(1/p+u)) ≤ ((p:ℝ)^2+p+1)*(m*(1+u))
      field_simp
      nlinarith

public theorem inversion_parameters {R S : ℕ} (hr : 0 < R) (lt : R < S)
    (cop : R.Coprime S) (h3 : 3 ∣ S-R) :
    ∃ m a : ℕ, 1 < m ∧ m.Coprime 42 ∧ 0 < a ∧
      S*(a*sigma 0 m+m) = R*(a*sigma 0 m+sigma 1 m) := by
  let D := S-R
  have hd : 0 < D := by unfold D; omega
  obtain ⟨s,hs,hb⟩ := large_primes hd S
  let n := ∏ q ∈ s, q^2
  obtain ⟨hn,cn,en,es,et,ge⟩ := abundance s hs
  have big : S*n < R*sigma 1 n := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have e : (S:ℝ)*n < (sigma 1 n : ℝ) := by
      apply lt_of_lt_of_le _ ge
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) hn'
    exact lt_of_lt_of_le (by exact_mod_cast e)
      (Nat.le_mul_of_pos_left _ hr)
  have unit : (R*sigma 1 n).Coprime D := by
    apply Nat.Coprime.mul_left ((Nat.coprime_sub_self_right lt.le).mpr cop)
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [es]; simp
  have eq : R*sigma 1 n ≡ S*n [MOD D] := by
    have t : (S : ZMod D) = R := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' lt.le]
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [es,en,t]
  obtain ⟨q,hq,hp,he⟩ := last_prime hd h3 unit eq (s.card+1) (n+7)
  have qp := hp.pos
  have co : n.Coprime (q^2) := (hp.coprime_iff_not_dvd.mpr
    (fun d => by have := Nat.le_of_dvd hn d; omega)).symm.pow_right _
  have l : S*n*q^2 < R*sigma 1 n*(q^2+q+1) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right big (by positivity))
      (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' l.le).mp he.symm
  have ha' := (Nat.sub_eq_iff_eq_add l.le).mp ha
  have ap : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at ha'
    omega
  refine ⟨n*q^2,a,lt_of_lt_of_le (by nlinarith : 1 < q^2) (Nat.le_mul_of_pos_left _ hn),cn.mul_left ((away hp (by omega)).pow_left _),ap,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime co,isMultiplicative_sigma.map_mul_of_coprime co,
    (square_sums hp).1,(square_sums hp).2,et,←pow_succ]
  have hds : D+R = S := Nat.sub_add_cancel lt.le
  rw [← hds] at ha' ⊢
  linear_combination -ha'

end CycReal
