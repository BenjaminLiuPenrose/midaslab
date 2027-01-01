module

public import CyclicProof.Interval

@[expose] public section

noncomputable section
namespace CyclicProof

theorem model_card (p n : ℕ) [Fact p.Prime] : Nat.card (Model p n) = p ^ n := by
  simp [Model, Nat.card_eq_fintype_card, ZMod.card]

theorem model_elem (p n : ℕ) [Fact p.Prime] : elem p (Model p n) := by
  intro x
  apply Multiplicative.toAdd.injective
  ext i
  simp [nsmul_eq_mul]

/-- In a group of exponent dividing a prime, the nontrivial cyclic subgroups
are precisely the subgroups of prime order. -/
theorem nontriv_eq_layer {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [Finite E]
    (he : elem p E) : nontriv E = layer E p := by
  have hp : p.Prime := Fact.out
  ext H
  change IsCyclic H ∧ H ≠ ⊥ ↔ Nat.card H = p
  constructor
  · rintro ⟨hcyc, hne⟩
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    have hd : Nat.card H ∣ p := by
      rw [← hx]
      apply orderOf_dvd_of_pow_eq_one
      exact Subtype.ext (he x)
    exact (Nat.dvd_prime hp |>.mp hd).resolve_left (mt Subgroup.card_eq_one.mp hne)
  · intro h
    exact ⟨isCyclic_of_prime_card h, fun hbot ↦ hp.ne_one (h.symm.trans (Subgroup.card_eq_one.mpr hbot))⟩

private theorem isoVectors {p n : ℕ} [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Finite V] [Module (ZMod p) V] (h : Nat.card V = p ^ n) :
    Nonempty (V ≃+ (Fin n → ZMod p)) := by
  let : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have dim : Module.finrank (ZMod p) V = n := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    have hc' : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hc', h] at hc
    exact hc.symm
  have heq : Module.finrank (ZMod p) V = Module.finrank (ZMod p) (Fin n → ZMod p) := by
    rw [Module.finrank_pi, Fintype.card_fin, dim]
  exact ⟨(LinearEquiv.ofFinrankEq _ _ heq).toAddEquiv⟩

theorem iso_elem {p n : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Finite G]
    (hg : Nat.card G = p ^ n) (he : elem p G) : Nonempty (G ≃* Model p n) := by
  have hz : ∀ x : Additive G, p • x = 0 := fun x => Additive.toMul.injective (he x.toMul)
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule hz
  obtain ⟨e⟩ := isoVectors (Additive G) ((Nat.card_congr Additive.toMul).trans hg)
  exact ⟨AddEquiv.toMultiplicativeRight e⟩

variable {G : Type} [Group G] [Finite G] {E : Type} [CommGroup E] [Finite E] {p n : ℕ}

omit [Finite G] in
theorem three_le_of_nonabelian (hp : p.Prime) (hg : Nat.card G = p ^ n)
    (hna : ¬ IsMulCommutative G) : 3 ≤ n := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! h
  apply hna
  interval_cases n
  · rw [pow_zero] at hg
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hg).1
    exact isMulCommutative_iff.mpr (fun _ _ ↦ Subsingleton.elim _ _)
  · rw [pow_one] at hg
    let := isCyclic_of_prime_card hg
    exact IsCyclic.isMulCommutative
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hg

/-- Every subgroup of index p in a finite p-group contains the commutator
subgroup, since the quotient is cyclic of prime order. -/
private theorem commutator_le_hyperplane (hp : p.Prime) (hg : Nat.card G = p ^ n)
    (hn : 1 ≤ n) (H : Subgroup G) (hH : Nat.card H = p ^ (n - 1)) :
    commutator G ≤ H := by
  have hi : H.index = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [Subgroup.index_mul_card, hg, hH, ← pow_succ', Nat.sub_add_cancel hn]
  let : H.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hg, hp.pow_minFac (by omega), hi])
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (H.index_eq_card.symm.trans hi)
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp IsCyclic.isMulCommutative

/-- In the nonabelian case, all subgroups of index p contain a fixed subgroup
of order p. In the elementary abelian model we can choose a line and a
hyperplane avoiding it, yielding strict inequality. -/
theorem layer_lt_of_nonabelian (hp : p.Prime) (hg : Nat.card G = p ^ n)
    (hE : Nat.card E = p ^ n) (he : elem p E) (hna : ¬ IsMulCommutative G) :
    Nat.card (layer G (p ^ (n - 1))) < Nat.card (layer E (p ^ (n - 1))) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := three_le_of_nonabelian hp hg hna
  have hd : p ^ 1 ∣ Nat.card (commutator G) := by
    have hdvd := (commutator G).card_subgroup_dvd_card
    rw [hg] at hdvd
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [pow_zero, Subgroup.card_eq_one] at hr
      exact hna ((commutator_eq_bot_iff G).mp hr)
    rw [hr]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨A, hA, hle⟩ := Sylow.exists_subgroup_card_pow_prime_le hp (commutator G) hd
  have hall : layer G (p ^ (n - 1)) = above A (p ^ (n - 1)) := by
    ext H
    exact ⟨fun h ↦ ⟨hle.trans (commutator_le_hyperplane hp hg (by omega) H h), h⟩,
      fun h ↦ h.2⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p
    (show p ^ (n - 1) ∣ Nat.card E by rw [hE]; exact pow_dvd_pow _ (Nat.sub_le _ _))
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ H := by
    by_contra! hall
    have ht : H = ⊤ := top_unique (fun x _ ↦ hall x)
    rw [ht, Subgroup.card_top, hE] at hH
    have := Nat.pow_right_injective hp.two_le hH
    omega
  have hB : Nat.card (Subgroup.zpowers x) = p ^ 1 := by
    rw [Nat.card_zpowers, pow_one]
    apply ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (he x))).resolve_left
    intro h
    exact hx ((orderOf_eq_one_iff.mp h).symm ▸ H.one_mem)
  rw [hall]
  apply lt_of_le_of_lt (above_le hp hg hE he A (Subgroup.zpowers x) hA hB (Nat.sub_le n 1))
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_lt_ncard ⟨fun _ h ↦ h.2,
    fun h ↦ hx (Subgroup.zpowers_le.mp ((h (show H ∈ layer E _ from hH)).1))⟩

end CyclicProof
