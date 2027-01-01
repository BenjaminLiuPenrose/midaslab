module

public import ClassProof.Count

@[expose] public section

namespace Gap
open Subgroup
open scoped Classical

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
/-- In a nilpotent subgroup, each proper subgroup has strictly larger normalizer. -/
private theorem larger {U I T : Subgroup G} (h : Group.IsNilpotent U)
    (hi : I < U) (ht : normalizer (I:Set G) ≤ T) : I < U ⊓ T := by
  have hlt : I.subgroupOf U < ⊤ :=
    lt_top_iff_ne_top.mpr (mt Subgroup.subgroupOf_eq_top.mp hi.not_ge)
  have hn := Group.normalizerCondition_of_isNilpotent (I.subgroupOf U) hlt
  rw [← subgroupOf_normalizer_eq hi.le] at hn
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt hn
  exact lt_of_le_of_ne (le_inf hi.le (le_normalizer.trans ht))
    (fun e => hx' (show (x:G) ∈ I by rw [e]; exact ⟨x.property,ht hx⟩))

/-- A nontrivial finite group with all proper subgroups nilpotent has a
nontrivial normal subgroup unless a maximal subgroup is already normal. -/
private theorem intersection_normal [Nontrivial G]
    (nil : ∀ U : Subgroup G, U ≠ ⊤ → Group.IsNilpotent U)
    (ha : ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal) :
    ∃ I : Subgroup G, I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.Normal := by
  let := Fintype.ofFinite (Subgroup G)
  let s := Finset.univ.filter (fun I : Subgroup G =>
    I ≠ ⊥ ∧ ∃ U V : Subgroup G, IsCoatom U ∧ IsCoatom V ∧ U ≠ V ∧ I = U ⊓ V)
  have ne : s.Nonempty := by
    by_contra h
    apply not_separated (inferInstance : Nontrivial G) ha
    intro U V hu hv hne
    by_contra hi
    exact h ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi,U,V,hu,hv,hne,rfl⟩⟩
  obtain ⟨I,hI,bound⟩ := Finset.exists_max_image s (fun T => Nat.card T) ne
  obtain ⟨hb,U,V,hu,hv,hne,he⟩ := (Finset.mem_filter.mp hI).2
  have hIU : I < U := by
    rw [he]
    exact inf_lt_left.mpr (fun h => hv.1 (hu.lt_iff.mp (lt_of_le_of_ne h hne)))
  have hIV : I < V := by
    rw [he]
    exact inf_lt_right.mpr (fun h => hu.1 (hv.lt_iff.mp (lt_of_le_of_ne h hne.symm)))
  refine ⟨I,hb,ne_top_of_lt hIU,normalizer_eq_top_iff.mp ?_⟩
  by_contra hp
  obtain ⟨T,hT,ht⟩ := (eq_top_or_exists_le_coatom _).resolve_left hp
  have eq (W : Subgroup G) (hw : IsCoatom W) (hw' : I < W) : W = T := by
    by_contra h
    have gt := larger (nil W hw.1) hw' ht
    exact (Nat.not_le.mpr (Subgroup.card_lt_of_lt gt))
      (bound (W ⊓ T) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,ne_bot_of_gt gt,W,T,hw,hT,h,rfl⟩))
  exact hne ((eq U hu hIU).trans (eq V hv hIV).symm)

theorem normal_max [Nontrivial G] (nil : ∀ U : Subgroup G, U ≠ ⊤ → Group.IsNilpotent U) :
    ∃ M : Subgroup G, IsCoatom M ∧ M.Normal := by
  suffices ∀ n : ℕ, ∀ (K : Type) [Group K] [Finite K] [Nontrivial K], Nat.card K ≤ n →
      (∀ U : Subgroup K, U ≠ ⊤ → Group.IsNilpotent U) →
      ∃ M : Subgroup K, IsCoatom M ∧ M.Normal from this _ G le_rfl nil
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ hk hn
    by_contra! ha
    obtain ⟨I,hb,ht,hi⟩ := intersection_normal hn ha
    have : Nontrivial (K ⧸ I) := QuotientGroup.nontrivial_iff.mpr ht
    have lt : Nat.card (K ⧸ I) < n := by
      rw [← I.index_eq_card]
      apply lt_of_lt_of_le _ hk
      have pos := I.index_pos
      have gt := I.one_lt_card_iff_ne_bot.mpr hb
      exact (show I.index < Nat.card I * I.index by nlinarith).trans_eq I.card_mul_index
    let f := QuotientGroup.mk' I
    have hf := QuotientGroup.mk'_surjective I
    obtain ⟨L,hL,hL'⟩ := ih _ lt (K ⧸ I) le_rfl (by
      intro U hu
      have ht' : U.comap f ≠ ⊤ := by
        intro eq
        apply hu
        apply Subgroup.comap_injective hf
        exact eq.trans (Subgroup.comap_top f).symm
      have h := hn _ ht'
      exact Group.nilpotent_of_surjective (f.subgroupComap U) (f.subgroupComap_surjective U hf))
    exact ha _ (Subgroup.isCoatom_comap_of_surjective hf hL) (hL'.comap f)
end Gap
