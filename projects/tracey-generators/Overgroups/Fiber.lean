module

public import Overgroups.Solvable

@[expose] public section

/-! Restriction and quotient maps for complements of a normal subgroup. -/

namespace Overgroups
open Subgroup

/-- Over a normal subgroup centralizing N, a complement restricts to a nontrivial
normal subgroup disjoint from N. -/
theorem restriction_fiber {G : Type} [Group G] [Finite G] (N A : Subgroup G)
    [N.Normal] [A.Normal] (ha : N < A) (hcen : A ≤ Subgroup.centralizer (N : Set G))
    (R : Subgroup G)
    (hR : R ∈ Set.range (fun M : {M : Subgroup G // N.IsComplement' M} => A ⊓ M.val)) :
    R.Normal ∧ R ≠ ⊥ ∧ N ⊔ R = A ∧ Disjoint N R := by
  obtain ⟨⟨M, hm⟩, rfl⟩ := hR
  change (A ⊓ M).Normal ∧ A ⊓ M ≠ ⊥ ∧ N ⊔ (A ⊓ M) = A ∧ Disjoint N (A ⊓ M)
  have he : N ⊔ (A ⊓ M) = A := by
    refine le_antisymm (sup_le ha.le inf_le_left) ?_
    intro x hx
    obtain ⟨⟨n,m⟩, rfl⟩ := hm.2 x
    have hmA : (m : G) ∈ A := (A.mul_mem_cancel_left (ha.le n.property)).mp hx
    exact Subgroup.mul_mem_sup n.property (show (m : G) ∈ A ⊓ M from ⟨hmA, m.property⟩)
  refine ⟨?_, ?_, he, hm.disjoint.mono_right inf_le_right⟩
  · rw [← normalizer_eq_top_iff, ← top_le_iff]
    refine le_trans (le_of_eq hm.sup_eq_top.symm) (sup_le ?_ ?_)
    · exact ((le_centralizer_iff.mp hcen).trans (centralizer_le
        (show (↑(A ⊓ M) : Set G) ⊆ A from fun _ hx => hx.1))).trans
          (centralizer_le_normalizer _)
    · exact (le_inf le_normalizer_of_normal M.le_normalizer).trans
        inf_normalizer_le_normalizer_inf
  · intro hbot
    rw [hbot, sup_bot_eq] at he
    exact ha.ne he

private theorem map_complement {G : Type} [Group G] {N R M : Subgroup G}
    [N.Normal] [R.Normal] (hm : N.IsComplement' M) (h : R ≤ M) :
    let q := QuotientGroup.mk' R
    (N.map q).IsComplement' (M.map q) := by
  let q := QuotientGroup.mk' R
  have he : (M.map q).comap q = M := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left h]
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · apply Subgroup.disjoint_def.mpr
    intro x hn hm'
    obtain ⟨n, hnN, rfl⟩ := mem_map.mp hn
    have hn' : n ∈ (M.map q).comap q := hm'
    rw [he] at hn'
    rw [Subgroup.disjoint_def.mp hm.disjoint hnN hn', map_one]
  · rw [← normal_mul, ← Subgroup.map_sup, hm.sup_eq_top,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective R), coe_top]

/-- Once the intersection with A is fixed to be R, the image of a complement
modulo R determines it, and the image is still a complement. -/
theorem restriction_inj {G : Type} [Group G] [Finite G] (N A R : Subgroup G)
    [N.Normal] [R.Normal] :
    let q := QuotientGroup.mk' R
    Nat.card {M : {M : Subgroup G // N.IsComplement' M} // A ⊓ M.val = R} ≤
      Nat.card {M : Subgroup (G ⧸ R) // (N.map q).IsComplement' M} := by
  let q := QuotientGroup.mk' R
  let S := {M : {M : Subgroup G // N.IsComplement' M} // A ⊓ M.val = R}
  have hR (M : S) : R ≤ M.val.val := (le_of_eq M.property.symm).trans inf_le_right
  let f : S → {M : Subgroup (G ⧸ R) // (N.map q).IsComplement' M} :=
    fun M => ⟨M.val.val.map q, map_complement M.val.property (hR M)⟩
  have hf (M : S) : (f M).val.comap q = M.val.val := by
    change (M.val.val.map q).comap q = _
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left (hR M)]
  apply Nat.card_le_card_of_injective f
  intro M K h
  apply Subtype.ext
  apply Subtype.ext
  rw [← hf M, ← hf K, h]

/-- A chief factor just above N has prime-power order in a finite solvable group. -/
theorem above_minimal {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤) :
    ∃ (A : Subgroup G) (q r : ℕ), A.Normal ∧ N < A ∧ q.Prime ∧ N.relIndex A = q ^ r ∧
      ∀ U : Subgroup G, U.Normal → N ≤ U → U ≤ A → U = N ∨ U = A := by
  let : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hk : f.ker = N := QuotientGroup.ker_mk' N
  obtain ⟨B, q, hne, hB, -, hq, hp, hmin⟩ := minimal_piece (G := G ⧸ N)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hp
  have hmap : (B.comap f).map f = B := map_comap_eq_self_of_surjective hf B
  have hi : N.relIndex (B.comap f) = Nat.card B := by
    have h := Subgroup.relIndex_ker (B.comap f) f
    rw [hk, hmap] at h
    exact h
  have hlt : N < B.comap f := by
    refine lt_of_le_not_ge (hk.ge.trans (f.ker_le_comap B)) ?_
    intro hle
    exact hne (Subgroup.card_eq_one.mp (hi.symm.trans (Subgroup.relIndex_eq_one.mpr hle)))
  refine ⟨B.comap f, q, r, inferInstance, hlt, hq, hi.trans hr, ?_⟩
  intro U hU hNU hUA
  rcases hmin (U.map f) (hU.map f hf) (map_le_iff_le_comap.mpr hUA) with h | h
  · exact Or.inl (le_antisymm (((U.map_eq_bot_iff).mp h).trans hk.le) hNU)
  · exact Or.inr ((comap_map_eq_self (hk.le.trans hNU)).symm.trans
      (congrArg (Subgroup.comap f) h))

end Overgroups
