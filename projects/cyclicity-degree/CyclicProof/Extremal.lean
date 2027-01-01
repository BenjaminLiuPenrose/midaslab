module

public import CyclicProof.Counts
public import CyclicProof.Comparison
public import CyclicProof.Layers

@[expose] public section

noncomputable section
namespace CyclicProof

variable {G : Type} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]

private theorem positive_count (hn : 0 < n) (p : ℕ) [Fact p.Prime] :
    0 < Nat.card (nontriv (Model p n)) := by
  have hp : p.Prime := Fact.out
  have h := elem_partition (model_elem p n)
  rw [model_card] at h
  have hgt : 1 < p^n := by simpa only [pow_zero] using Nat.pow_lt_pow_right hp.one_lt hn
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, zero_mul] at h
  omega

private theorem equal_counts (hg : Nat.card G = p ^ n) (he : elem p G) :
    Nat.card (nontriv G) = Nat.card (nontriv (Model p n)) := by
  have hp : p.Prime := Fact.out
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt)
  rw [← elem_partition he, ← elem_partition (model_elem p n), hg, model_card]

private def mid (G : Type) [Group G] (p n : ℕ) :=
  ∑ k ∈ Finset.Ico 2 n, Nat.card (layer G (p^k))

private theorem mid_le (hg : Nat.card G = p ^ n) :
    mid G p n * Nat.card (nontriv (Model p n)) ≤
    mid (Model p n) p n * Nat.card (nontriv G) := by
  unfold mid
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hk
  exact comparison hg (model_card p n) (model_elem p n) (by omega) hr

private theorem mid_strict (hg : Nat.card G = p ^ n) (hna : ¬IsMulCommutative G) :
    mid G p n < mid (Model p n) p n := by
  have hp : p.Prime := Fact.out
  have hn := three_le_of_nonabelian hp hg hna
  apply Finset.sum_lt_sum
  · intro k hk
    exact layer_le hp hg (model_card p n) (model_elem p n) (Finset.mem_Ico.mp hk).2.le
  · exact ⟨n-1, Finset.mem_Ico.mpr (by omega),
      layer_lt_of_nonabelian hp hg (model_card p n) (model_elem p n) hna⟩

private theorem ratio_arithmetic (c e s t u : ℕ) (h : s < c) (he : 0 < e)
    (hc : c ≤ e) (htu : t * e ≤ u * c) :
    (1 + e) * (2 + s + t) < (1 + c) * (2 + e + u) := by
  have tle : t ≤ u := Nat.le_of_mul_le_mul_right
    (htu.trans (Nat.mul_le_mul_left _ hc)) he
  calc
    _ ≤ (1 + e) * (1 + c + t) := Nat.mul_le_mul_left _ (by omega)
    _ = (1 + e) * (1 + c) + (t + t * e) := by ring
    _ ≤ (1 + e) * (1 + c) + (u + u * c) := by omega
    _ < (1 + e) * (1 + c) + (u + u * c) + (1 + c) := by omega
    _ = _ := by ring

/-- Cross-multiplied strict inequality for every group outside the isomorphism class. -/
theorem strict_of_no_iso (hg : Nat.card G = p ^ n) (h : ¬ Nonempty (G ≃* Model p n)) :
    Nat.card (cycles (Model p n)) * Nat.card (Subgroup G) <
    Nat.card (cycles G) * Nat.card (Subgroup (Model p n)) := by
  have hn : 2 ≤ n := le_of_not_gt (mt (small_iso hg) h)
  have hp : p.Prime := Fact.out
  have hE := model_card p n
  have he := model_elem p n
  rw [card_cycles, card_cycles, layer_sum hp hg hn, layer_sum hp hE hn, ← nontriv_eq_layer he]
  by_cases hpow : elem p G
  · have hna : ¬ IsMulCommutative G := fun hc => h ((iso_iff_elem hg).mpr ⟨hc,hpow⟩)
    rw [← nontriv_eq_layer hpow, equal_counts hg hpow]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (mid_strict hg hna) _) (by omega)
  · exact ratio_arithmetic _ _ _ _ _ (layer_lt_nontriv hp hpow) (positive_count (by omega) p)
      (nontriv_le hg hE he) (mid_le hg)

theorem extremal (hg : Nat.card G = p ^ n) :
    Nat.card (cycles (Model p n)) * Nat.card (Subgroup G) ≤
      Nat.card (cycles G) * Nat.card (Subgroup (Model p n)) ∧
    (Nat.card (cycles (Model p n)) * Nat.card (Subgroup G) =
      Nat.card (cycles G) * Nat.card (Subgroup (Model p n)) ↔
        Nonempty (G ≃* Model p n)) := by
  by_cases h : Nonempty (G ≃* Model p n)
  · have he := ((iso_iff_elem hg).mp h).2
    have hc := Nat.card_congr h.some.mapSubgroup.toEquiv
    rw [card_cycles, card_cycles, hc, equal_counts hg he]
    exact ⟨le_rfl, iff_of_true rfl h⟩
  · have hlt := strict_of_no_iso hg h
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩

end CyclicProof
