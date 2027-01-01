module
public import Overgroups.Solvable

@[expose] public section

/-! A noncentral layer above an abelian minimal normal subgroup. -/
namespace Overgroups
open Subgroup
variable {G : Type} [Group G] [Finite G] {N A M : Subgroup G}
  [N.Normal] [A.Normal] [IsMulCommutative N]

omit [IsMulCommutative N] in
private theorem prime_separated {p q r : ℕ} (hp : p.Prime) (hn : IsPGroup p N)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (ha : N ≤ A) (hr : N.relIndex A = q ^ r)
    (hnc : ¬ A ≤ centralizer (N : Set G)) : p ≠ q := by
  rintro rfl
  let : Fact p.Prime := ⟨hp⟩
  have hnb : N ≠ ⊥ := by
    intro h
    exact hnc (le_centralizer_iff.mpr (h.le.trans bot_le))
  have hnon : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp
    ((one_lt_card_iff_ne_bot N).mpr hnb)
  obtain ⟨k,hk,hc⟩ := hn.nontrivial_iff_card.mp hnon
  have ha' : IsPGroup p A := by
    have he := N.relIndex_mul_card A
    rw [hr,inf_of_le_left ha,hc,← pow_add] at he
    exact IsPGroup.of_card he.symm
  let f : A →* MulAut N := MulAut.conjNormal.comp A.subtype
  let : MulAction A N := MulAction.compHom N f
  have h1 : (1 : N) ∈ MulAction.fixedPoints A N := fun a => map_one (f a)
  have hd : p ∣ Nat.card N := by rw [hc]; exact dvd_pow_self p hk.ne'
  obtain ⟨x,hx,hnx⟩ := ha'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd h1
  have hx' : (x : G) ∈ N ⊓ centralizer (A : Set G) := by
    refine ⟨x.property, mem_centralizer_iff.mpr fun y hy => ?_⟩
    have : y * (x : G) * y⁻¹ = x := congrArg Subtype.val (hx (⟨y,hy⟩ : A))
    exact mul_inv_eq_iff_eq_mul.mp this
  rcases hmin (N ⊓ centralizer (A : Set G)) inferInstance inf_le_left with h|h
  · rw [h,mem_bot] at hx'
    exact hnx (Subtype.ext hx'.symm)
  · exact hnc (le_centralizer_iff.mpr (h.symm.le.trans inf_le_right))

omit [Finite G] [A.Normal] [IsMulCommutative N] in
private theorem split_intersection (hm : N.IsComplement' M) (ha : N ≤ A) :
    N ⊔ (A ⊓ M) = A := by
  refine le_antisymm (sup_le ha inf_le_left) ?_
  intro x hx
  obtain ⟨y,hy,z,hz,h⟩ := mem_sup_of_normal_left.mp
    (show x ∈ N ⊔ M by rw [hm.sup_eq_top]; trivial)
  subst x
  exact Subgroup.mul_mem_sup hy ⟨(A.mul_mem_cancel_left (ha hy)).mp hx, hz⟩

omit [Finite G] in
private theorem recover_noncentral (hm : N.IsComplement' M) (ha : N ≤ A)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (hnc : ¬ A ≤ centralizer (N : Set G)) :
    normalizer (↑(A ⊓ M) : Set G) = M := by
  let R := A ⊓ M
  let U := normalizer (R : Set G)
  have hmu : M ≤ U := (le_inf le_normalizer_of_normal M.le_normalizer).trans
    inf_normalizer_le_normalizer_inf
  have hno : (N ⊓ U).Normal := by
    rw [← normalizer_eq_top_iff, ← top_le_iff]
    apply le_trans hm.sup_eq_top.symm.le
    refine sup_le ?_ ?_
    · exact (N.le_centralizer.trans (centralizer_le (show (↑(N ⊓ U) : Set G) ⊆ N
        from fun _ hx => hx.1))).trans (centralizer_le_normalizer _)
    · exact (le_inf le_normalizer_of_normal (hmu.trans U.le_normalizer)).trans
        inf_normalizer_le_normalizer_inf
  rcases hmin _ hno inf_le_left with h|h
  · refine le_antisymm ?_ hmu
    intro x hx
    obtain ⟨y,hy,z,hz,he⟩ := mem_sup_of_normal_left.mp
      (show x ∈ N ⊔ M by rw [hm.sup_eq_top]; trivial)
    subst x
    have hy' : y ∈ N ⊓ U := ⟨hy,(U.mul_mem_cancel_right (hmu hz)).mp hx⟩
    rw [h,mem_bot] at hy'
    rw [hy',one_mul]
    exact hz
  · have hnu : N ≤ U := h.symm.le.trans inf_le_right
    have hr : R.Normal := normalizer_eq_top_iff.mp
      (top_unique (hm.sup_eq_top.symm.le.trans (sup_le hnu hmu)))
    have hd : Disjoint R N := hm.disjoint.symm.mono_left inf_le_right
    exact (hnc ((split_intersection hm ha).symm.le.trans (sup_le N.le_centralizer
      (commutator_eq_bot_iff_le_centralizer.mp (commutator_eq_bot_of_disjoint hd))))).elim

/-- A complement is uniquely encoded by a Sylow q-subgroup of A. -/
theorem count_noncentral (N A : Subgroup G) [N.Normal] [A.Normal] [IsMulCommutative N]
    {p q r : ℕ} (hp : p.Prime) (hn : IsPGroup p N)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (ha : N < A) (hq : q.Prime) (hr : N.relIndex A = q ^ r)
    (hnc : ¬ A ≤ centralizer (N : Set G)) :
    Nat.card {M : Subgroup G // N.IsComplement' M} ≤ Nat.card N := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hne := prime_separated hp hn hmin ha.le hr hnc
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hn
  let C := {M : Subgroup G // N.IsComplement' M}
  let B (M : C) := M.val.subgroupOf A
  have hb (M : C) : Nat.card (B M) = q ^ r := by
    have h := N.relIndex_mul_card (A ⊓ M.val)
    have hd := M.property.disjoint.mono_right (show A ⊓ M.val ≤ M.val from inf_le_right)
    rw [hd.eq_bot,Subgroup.card_bot,mul_one,← Subgroup.relIndex_sup_left,
      split_intersection M.property ha.le,hr] at h
    rw [← card_map_of_injective A.subtype_injective, show (B M).map A.subtype = A ⊓ M.val by
      unfold B; rw [subgroupOf_map_subtype,inf_comm]]
    exact h.symm
  have hi (M : C) : (B M).index = Nat.card N := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B M))
    rw [card_mul_index,hb]
    have h := N.relIndex_mul_card A
    rw [inf_of_le_left ha.le,hr] at h
    exact h.symm
  have hnq (M : C) : ¬ q ∣ (B M).index := by
    rw [hi,hk]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
  let code (M : C) : Sylow q A := (IsPGroup.of_card (hb M)).toSylow (hnq M)
  have inj : Function.Injective code := by
    intro M M' h
    have he : B M = B M' := congrArg Sylow.toSubgroup h
    have hr' : A ⊓ M.val = A ⊓ M'.val := by
      have := congrArg (Subgroup.map A.subtype) he
      simpa only [B, subgroupOf_map_subtype, inf_comm] using this
    apply Subtype.ext
    rw [← recover_noncentral M.property ha.le hmin hnc, hr',
      recover_noncentral M'.property ha.le hmin hnc]
  cases isEmpty_or_nonempty C with
  | inl h => change Nat.card C ≤ _; simp
  | inr h =>
    obtain ⟨M⟩ := h
    apply (Nat.card_le_card_of_injective code inj).trans
    exact Nat.le_of_dvd Nat.card_pos ((code M).card_dvd_index.trans (dvd_of_eq (hi M)))

end Overgroups
