module

public import CyclicProof.Base

@[expose] public section

/-! Layer counts in subgroup intervals via incidence with elements. -/

namespace CyclicProof

open Subgroup

noncomputable section

variable {G : Type} [Group G] [Finite G] {E : Type} [CommGroup E] [Finite E]
  {p n k a b : ℕ}

private def outside (A : Subgroup G) : Finset G :=
  (Set.toFinite {x : G | x ∉ A}).toFinset

private lemma mem_outside {A : Subgroup G} {x : G} :
    x ∈ outside A ↔ x ∉ A := Set.Finite.mem_toFinset _

private lemma card_outside (A : Subgroup G) : (outside A).card = Nat.card G - Nat.card A := by
  change ((Set.toFinite ((A : Set G)ᶜ)).toFinset).card = _
  rw [← Set.ncard_eq_toFinset_card, Set.ncard_compl, ← Nat.card_coe_set_eq]
  rfl

private def overFin (A : Subgroup G) (m : ℕ) : Finset (Subgroup G) :=
  (Set.toFinite (above A m)).toFinset

private lemma mem_over {A U : Subgroup G} {m : ℕ} :
    U ∈ overFin A m ↔ A ≤ U ∧ Nat.card U = m := Set.Finite.mem_toFinset _

private lemma card_over (A : Subgroup G) (m : ℕ) :
    (overFin A m).card = Nat.card (above A m) := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card]
  rfl

/-- Count pairs consisting of an overgroup of A and one of its elements outside A. -/
private theorem incidences (A : Subgroup G) (m : ℕ) :
    (overFin A m).card * (m - Nat.card A) =
      ∑ x ∈ outside A, (overFin (A ⊔ zpowers x) m).card := by
  classical
  let R (U : Subgroup G) (x : G) := x ∈ U
  have he (U : Subgroup G) (hU : U ∈ overFin A m) :
      ((outside A).bipartiteAbove R U).card = m - Nat.card A := by
    obtain ⟨hAU, hcard⟩ := mem_over.mp hU
    have h : (outside A).bipartiteAbove R U =
        (Set.toFinite ((U : Set G) \ (A : Set G))).toFinset := by
      ext x
      rw [Finset.mem_bipartiteAbove, mem_outside, Set.Finite.mem_toFinset]
      exact and_comm
    rw [h, ← Set.ncard_eq_toFinset_card, Set.ncard_sdiff (show (A : Set G) ⊆ U from hAU),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card U - Nat.card A = _
    rw [hcard]
  have hh (x : G) : (overFin A m).bipartiteBelow R x = overFin (A ⊔ zpowers x) m := by
    ext U
    rw [Finset.mem_bipartiteBelow, mem_over, mem_over, sup_le_iff, zpowers_le]
    change (_ ∧ _) ∧ x ∈ U ↔ _
    tauto
  simp_rw [← hh, ← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
  rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul]

omit [Finite E] in
private theorem enlarge_elementary (hp : p.Prime) (he : elem p E) (A : Subgroup E)
    (hA : Nat.card A = p ^ a) (x : E) (hx : x ∉ A) :
    Nat.card (A ⊔ zpowers x : Subgroup E) = p ^ (a+1) := by
  have hd : A.relIndex (zpowers x) ∣ p :=
    (A.relIndex_dvd_card (zpowers x)).trans (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one (he x))
  have hi : A.relIndex (zpowers x) = p :=
    (Nat.dvd_prime hp |>.mp hd).resolve_left
      (fun h => hx (Subgroup.relIndex_eq_one.mp h (mem_zpowers x)))
  have hu := A.relIndex_mul_card (A ⊔ zpowers x)
  rw [inf_of_le_left le_sup_left, relIndex_sup_left, hi, hA] at hu
  exact hu.symm.trans (pow_succ' p a).symm

private theorem enlarge_any (hp : p.Prime) (hn : Nat.card G = p ^ n) (A : Subgroup G)
    (hA : Nat.card A = p ^ a) (x : G) (hx : x ∉ A) :
    ∃ U : Subgroup G, Nat.card U = p ^ (a+1) ∧ A ≤ U ∧ U ≤ A ⊔ zpowers x := by
  let L := A ⊔ zpowers x
  have hlt : Nat.card A < Nat.card L := by
    apply lt_of_not_ge
    intro h
    have e : A = L := Subgroup.eq_of_le_of_card_ge le_sup_left h
    exact hx (e.ge ((le_sup_right : zpowers x ≤ L) (mem_zpowers x)))
  have hd : Nat.card L ∣ p ^ n := hn ▸ L.card_subgroup_dvd_card
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [hA, hr, Nat.pow_lt_pow_iff_right hp.one_lt] at hlt
  apply Sylow.exists_subgroup_card_pow_prime_le_le hp _ _ le_sup_left
  · rw [hA]
    exact pow_dvd_pow _ (by omega)
  · change p ^ (a+1) ∣ Nat.card L
    rw [hr]
    exact pow_dvd_pow _ hlt

private theorem over_small (A : Subgroup G) (m : ℕ) (h : m < Nat.card A) :
    (overFin A m).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro H hh
  obtain ⟨hAH, he⟩ := mem_over.mp hh
  exact h.not_ge ((Subgroup.card_le_of_le hAH).trans_eq he)

private theorem over_same (A : Subgroup G) (m : ℕ) (h : Nat.card A = m) :
    (overFin A m).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨A, Finset.ext fun H => ?_⟩
  rw [mem_over, Finset.mem_singleton]
  constructor
  · rintro ⟨hAH,hH⟩
    exact (Subgroup.eq_of_le_of_card_ge hAH (hH.trans h.symm).le).symm
  · rintro rfl
    exact ⟨le_rfl,h⟩

private theorem over_le (hp : p.Prime) (hG : Nat.card G = p ^ n) (hE : Nat.card E = p ^ n)
    (he : elem p E) (A : Subgroup G) (B : Subgroup E)
    (hA : Nat.card A = p ^ a) (hB : Nat.card B = p ^ a) (hk : k ≤ n) :
    (overFin A (p ^ k)).card ≤ (overFin B (p ^ k)).card := by
  generalize hr : k - a = r
  induction r using Nat.strong_induction_on generalizing a A B with
  | ind r ih =>
    rcases lt_trichotomy a k with hlt | heq | hgt
    · have hb : (outside B).Nonempty := by
        rw [← Finset.card_pos, card_outside, hE, hB]
        apply Nat.sub_pos_of_lt
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (hlt.trans_le hk)
      obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image (outside B)
        (fun z => (overFin (B ⊔ zpowers z) (p ^ k)).card) hb
      have hb' := enlarge_elementary hp he B hB y (mem_outside.mp hy)
      have low (x : G) (hx : x ∈ outside A) :
          (overFin (A ⊔ zpowers x) (p ^ k)).card ≤
            (overFin (B ⊔ zpowers y) (p ^ k)).card := by
        obtain ⟨U,hU,-,hu⟩ := enlarge_any hp hG A hA x (mem_outside.mp hx)
        refine le_trans (Finset.card_le_card ?_) (ih (k - (a+1)) (by omega)
          U (B ⊔ zpowers y) hU hb' rfl)
        intro K hK
        obtain ⟨hl, hm⟩ := mem_over.mp hK
        exact mem_over.mpr ⟨hu.trans hl, hm⟩
      have heq : (outside A).card = (outside B).card := by
        rw [card_outside, card_outside, hG, hE, hA, hB]
      apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt
        ((Nat.pow_lt_pow_iff_right hp.one_lt).mpr hlt))
      rw [← hA, incidences, hA, ← hB, incidences]
      refine (Finset.sum_le_sum low).trans ?_
      rw [Finset.sum_const, heq]
      exact Finset.card_nsmul_le_sum _ _ _ hmin
    · subst a
      rw [over_same A _ hA, over_same B _ hB]
    · rw [over_small A _ (hA.symm ▸ (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hgt)]
      exact Nat.zero_le _

/-- The elementary abelian group gives an upper bound for each fixed-order interval. -/
theorem above_le (hp : p.Prime) (hG : Nat.card G = p ^ n) (hE : Nat.card E = p ^ n)
    (he : elem p E) (A : Subgroup G) (B : Subgroup E)
    (hA : Nat.card A = p ^ a) (hB : Nat.card B = p ^ a) (hk : k ≤ n) :
    Nat.card (above A (p ^ k)) ≤ Nat.card (above B (p ^ k)) := by
  rw [← card_over, ← card_over]
  exact over_le hp hG hE he A B hA hB hk

/-- In the elementary abelian group the number of outside elements gains a
factor p at each proper ambient layer. -/
private theorem outside_gain (hp : p.Prime) (hE : Nat.card E = p ^ n)
    (B : Subgroup E) (hB : Nat.card B = p ^ b) (hk : k < n) :
    p * (p ^ k - Nat.card B) ≤ (outside B).card := by
  rw [card_outside, hE, hB, Nat.mul_sub]
  have h1 : p * p ^ k ≤ p ^ n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp.pos hk
  have h2 : p ^ b ≤ p * p ^ b := Nat.le_mul_of_pos_left _ hp.pos
  omega

/-- For each step by which the lower endpoint is larger than the model's
endpoint, the count loses at least a factor of p in a proper layer. -/
theorem above_weighted_le (hp : p.Prime) (hG : Nat.card G = p ^ n) (hE : Nat.card E = p ^ n)
    (he : elem p E) (A : Subgroup G) (B : Subgroup E)
    (hA : Nat.card A = p ^ a) (hB : Nat.card B = p ^ b) (hba : b ≤ a) (hk : k < n) :
    p ^ (a - b) * Nat.card (above A (p ^ k)) ≤ Nat.card (above B (p ^ k)) := by
  rw [← card_over, ← card_over]
  by_cases hak : k < a
  · rw [over_small A _ (hA.symm ▸ (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hak), mul_zero]
    exact Nat.zero_le _
  generalize hr : a - b = r
  induction r generalizing b B with
  | zero =>
    have e : b = a := by omega
    subst b
    rw [pow_zero, one_mul]
    exact over_le hp hG hE he A B hA hB hk.le
  | succ r ih =>
    have hlt : Nat.card B < p ^ k := by
      rw [hB]
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hlt)
    rw [incidences B]
    have step (x : E) (hx : x ∈ outside B) :
        p ^ r * (overFin A (p ^ k)).card ≤ (overFin (B ⊔ zpowers x) (p ^ k)).card :=
      ih _ (enlarge_elementary hp he B hB x (mem_outside.mp hx)) (by omega) (by omega)
    calc
      _ = p * (p ^ k - Nat.card B) * (p ^ r * (overFin A (p ^ k)).card) := by
        rw [pow_succ]
        ac_rfl
      _ ≤ (outside B).card * (p ^ r * (overFin A (p ^ k)).card) :=
        Nat.mul_le_mul_right _ (outside_gain hp hE B hB hk)
      _ ≤ _ := by
        rw [← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ step

end
end CyclicProof
