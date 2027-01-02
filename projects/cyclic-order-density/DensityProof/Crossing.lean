module
public import DensityProof.Bounds

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

theorem prime_sum (N : ℕ) (c : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ N < p) ∧ c < ∑ p ∈ s, 1 / (p : ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  let f := {p | Nat.Prime p}.indicator fun p => 1 / (p : ℝ)
  have hf : 0 ≤ f := fun i => by
    simp only [Pi.zero_apply,f,Set.indicator]
    split <;> positivity
  apply summable_of_sum_le (c := c + ∑ i ∈ range (N+1), f i) hf
  intro t
  rw [← sum_filter_add_sum_filter_not t (fun i => N < i)]
  apply add_le_add
  · let u := (t.filter fun i => N < i).filter Nat.Prime
    have hu : ∀ p ∈ u, p.Prime ∧ N < p := by
      simp only [u,mem_filter]
      tauto
    have e : ∑ p ∈ t with N < p, f p = ∑ p ∈ u, 1 / (p : ℝ) := by
      unfold u
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.Prime <;> simp [f,h]
    exact e.le.trans (h u hu)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hi).2))
    · intro i _ _
      exact hf i

variable {n : ℕ} {a b : ℝ}

theorem trivial_score (hn : 0 < n) : score n (Multiplicative (ZMod 1)) = 1 := by
  have e (x : Multiplicative (ZMod 1)) : orderOf x = 1 := orderOf_eq_one_iff.mpr (Subsingleton.elim x 1)
  simp [score,mass,e,hit,(weight_pos hn).ne']

theorem crossing (hn : 2 ≤ n) (ha : 1 ≤ a) (hab : a < b) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), a < score n G ∧ score n G < b := by
  by_contra! avoid
  obtain ⟨k,hk⟩ := exists_nat_gt (a / (b-a) + 1)
  have grow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ max n k < p) :
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        (∀ x : G, orderOf x ∣ n * ∏ r ∈ s, r) ∧
        1 + (∑ r ∈ s, 1 / (r : ℝ)) / (2 * n) ≤ score n G ∧ score n G ≤ a := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Multiplicative (ZMod 1),inferInstance,inferInstance,?_,?_⟩
      · intro x
        rw [Subsingleton.elim x 1,orderOf_one]
        exact one_dvd _
      · simp [trivial_score (show 0 < n by omega),ha]
    | @insert p s hps ih =>
      obtain ⟨hp,hpn⟩ := hs p (mem_insert_self _ _)
      have hs' := fun r hr => hs r (mem_insert_of_mem hr)
      obtain ⟨G,hG,hF,hx,hlo,hhi⟩ := ih hs'
      have hc : p.Coprime n :=
        hp.coprime_iff_not_dvd.mpr fun h => (Nat.not_le.mpr (by omega)) (Nat.le_of_dvd (by omega) h)
      have hm : p.Coprime (∏ r ∈ s, r) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        apply (Nat.coprime_primes hp (hs' r hr).1).mpr
        exact fun e => hps (e.symm ▸ hr)
      obtain ⟨K,hK,hFK,d,hy,he,hmin,hmax⟩ := next_score hn hp hc hm hx
      have hd : 0 ≤ d := le_trans (by positivity) hmin
      have hg : 1 ≤ score n G := le_trans (by exact le_add_of_nonneg_right (by positivity)) hlo
      refine ⟨K,hK,hFK,?_,?_,?_⟩
      · rwa [prod_insert hps]
      · rw [he,sum_insert hps,add_div]
        nlinarith [mul_le_mul_of_nonneg_right hg hd]
      · by_contra! h
        have hk' : (k : ℝ) < p := by exact_mod_cast (show k < p by omega)
        have hp' : (0 : ℝ) < p - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
        have e : a / ((p : ℝ) - 1) < b - a := by
          rw [div_lt_iff₀ hp',mul_comm]
          exact (div_lt_iff₀ (sub_pos.mpr hab)).mp (by linarith)
        apply (avoid K hK hFK h).not_gt
        rw [he]
        calc
          _ ≤ a * (1 + 1 / ((p : ℝ)-1)) :=
            mul_le_mul hhi (by gcongr) (by positivity) (by linarith)
          _ < b := by rw [mul_add,mul_one,mul_one_div]; linarith
  have hn' : (0 : ℝ) < 2 * n := by positivity
  obtain ⟨s,hs,ht⟩ := prime_sum (max n k) (a * (2*n))
  obtain ⟨G,hG,hF,_,hlo,hhi⟩ := grow s hs
  linarith [(lt_div_iff₀ hn').mpr ht]

end OrderDensity
end
