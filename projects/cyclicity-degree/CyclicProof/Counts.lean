module

public import CyclicProof.Elementary

@[expose] public section

namespace CyclicProof

theorem card_cycles (G : Type) [Group G] [Finite G] :
    Nat.card (cycles G) = 1 + Nat.card (nontriv G) := by
  have hs : cycles G = insert ⊥ (nontriv G) := by
    ext H
    rw [Set.mem_insert_iff]
    change IsCyclic H ↔ H = ⊥ ∨ IsCyclic H ∧ H ≠ ⊥
    constructor
    · intro h
      exact or_iff_not_imp_left.mpr (fun hne ↦ ⟨h, hne⟩)
    · rintro (rfl | h)
      · infer_instance
      · exact h.1
  have hbot : (⊥ : Subgroup G) ∉ nontriv G := fun h ↦ h.2 rfl
  rw [hs, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hbot, add_comm]

/-- A witness to failure of the exponent condition generates an extra cyclic
subgroup outside the layer of subgroups of order p. -/
theorem layer_lt_nontriv {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hne : ¬ elem p G) :
    Nat.card (layer G p) < Nat.card (nontriv G) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  refine Set.ncard_lt_ncard ?_
  constructor
  · intro H h
    change Nat.card H = p at h
    exact ⟨isCyclic_of_prime_card h, fun hb ↦ hp.ne_one (h.symm.trans (Subgroup.card_eq_one.mpr hb))⟩
  · intro h
    obtain ⟨x, hx⟩ := not_forall.mp hne
    have hbot : Subgroup.zpowers x ≠ ⊥ := by
      rw [Ne, Subgroup.zpowers_eq_bot]
      rintro rfl
      exact hx (one_pow p)
    have hcard : Nat.card (Subgroup.zpowers x) = p := h ⟨inferInstance, hbot⟩
    rw [Nat.card_zpowers] at hcard
    exact hx (hcard ▸ pow_orderOf_eq_one x)

theorem iso_iff_elem {G : Type} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hg : Nat.card G = p ^ n) :
    Nonempty (G ≃* Model p n) ↔ IsMulCommutative G ∧ elem p G := by
  constructor
  · rintro ⟨e⟩
    constructor
    · apply isMulCommutative_iff.mpr
      intro x y
      apply e.injective
      rw [map_mul, map_mul, mul_comm]
    · intro x
      apply e.injective
      rw [map_pow, map_one, model_elem p n (e x)]
  · rintro ⟨hc, he⟩
    let : CommGroup G := CommGroup.mk (isMulCommutative_iff.mp hc)
    exact iso_elem hg he

theorem small_iso {G : Type} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hg : Nat.card G = p ^ n) (hn : n < 2) : Nonempty (G ≃* Model p n) := by
  apply (iso_iff_elem hg).mpr
  constructor
  · by_contra hna
    have := three_le_of_nonabelian Fact.out hg hna
    omega
  · intro x
    interval_cases n
    · rw [pow_zero] at hg
      let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hg).1
      exact Subsingleton.elim _ _
    · rw [pow_one] at hg
      exact hg ▸ (pow_card_eq_one' (x := x))

end CyclicProof
