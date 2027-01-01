module

public import GapProof.ChainAction

@[expose] public section

/-!
# Passing to the faithful quotient

If G = AB with A cyclic of prime-power order and B cyclic, every
maximal subgroup M containing B contains every proper subgroup of A.
We use the quotient by the core of M and the derangement argument.
-/

namespace Gap.ChainAux

open Subgroup
open scoped Pointwise Classical

variable {G : Type} [Group G] {A B C M : Subgroup G}

private theorem cyclic_image {L : Type} [Group L] (f : G →* L) (h : IsCyclic A) :
    IsCyclic (A.map f) := by
  obtain ⟨x,rfl⟩ := A.isCyclic_iff_exists_zpowers_eq.mp h
  rw [MonoidHom.map_zpowers]
  exact isCyclic_zpowers _

private theorem maximal_image {L : Type} [Group L] (f : G →* L) (hs : Function.Surjective f)
    (hk : f.ker ≤ M) (hm : IsCoatom M) : IsCoatom (M.map f) := by
  have e := comap_map_eq_self hk
  constructor
  · intro h
    rw [h,comap_top] at e
    exact hm.1 e.symm
  · intro Y hY
    have h : (M.map f).comap f < Y.comap f :=
      lt_of_le_of_ne (comap_mono hY.le) (fun eq => hY.ne (comap_injective hs eq))
    rw [e] at h
    exact comap_injective hs ((hm.2 _ h).trans (comap_top f).symm)

private theorem core_free {L : Type} [Group L] (f : G →* L) (hs : Function.Surjective f)
    (hk : f.ker = M.normalCore) : (M.map f).normalCore = ⊥ := by
  have e := comap_map_eq_self (f:=f) (H:=M) (hk.trans_le M.normalCore_le)
  have le : (M.map f).normalCore.comap f ≤ M :=
    (comap_mono (f:=f) (M.map f).normalCore_le).trans e.le
  have hn := (M.map f).normalCore_normal.comap f
  apply comap_injective hs
  change _ = f.ker
  exact le_antisymm ((normal_le_normalCore.mpr le).trans hk.ge) (Subgroup.ker_le_comap f _)

variable [Finite G]

/-- Subgroups of a cyclic p-group are comparable. -/
private theorem compare_subgroups {p : ℕ} [Fact p.Prime] (hp : IsPGroup p A) (ha : IsCyclic A)
    (hb : B ≤ A) (hc : C ≤ A) : B ≤ C ∨ C ≤ B := by
  obtain ⟨b,eb⟩ := IsPGroup.iff_card.mp (hp.to_subgroup (B.subgroupOf A))
  obtain ⟨c,ec⟩ := IsPGroup.iff_card.mp (hp.to_subgroup (C.subgroupOf A))
  have e : B.subgroupOf A ≤ C.subgroupOf A ∨ C.subgroupOf A ≤ B.subgroupOf A := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, IsCyclic.subgroup_le_iff_card_dvd,eb,ec]
    exact (le_total b c).imp (pow_dvd_pow p) (pow_dvd_pow p)
  exact e.imp (fun f x hx => f (show (⟨x,hb hx⟩ : A) ∈ B.subgroupOf A from hx))
    (fun f x hx => f (show (⟨x,hc hx⟩ : A) ∈ C.subgroupOf A from hx))

theorem proper_le_maximal {p : ℕ} [Fact p.Prime] (hp : IsPGroup p A)
    (ha : IsCyclic A) (hb : IsCyclic B)
    (full : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x*y=g)
    (hm : IsCoatom M) (hbm : B ≤ M) (hc : C < A) : C ≤ M := by
  let f := QuotientGroup.mk' M.normalCore
  have hs : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hk : f.ker = M.normalCore := QuotientGroup.ker_mk' _
  have hk' : f.ker ≤ M := hk.trans_le M.normalCore_le
  have fullM (g : G) : ∃ x ∈ A, ∃ y ∈ M, x*y=g := by
    obtain ⟨x,hx,y,hy,e⟩ := full g
    exact ⟨x,hx,y,hbm hy,e⟩
  have e : M.map f = B.map f := by
    apply le_antisymm _ (map_mono hbm)
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := full g
    have hx' : x ∈ f.ker :=
      hk.ge (stabilizes_all ha fullM ⟨hx,(M.mul_mem_cancel_right (hbm hy)).mp hg⟩)
    rw [map_mul, MonoidHom.mem_ker.mp hx',one_mul]
    exact mem_map_of_mem f hy
  have hf (g : G ⧸ M.normalCore) : ∃ x ∈ A.map f, ∃ y ∈ M.map f, x*y=g := by
    obtain ⟨z,rfl⟩ := hs g
    obtain ⟨x,hx,y,hy,rfl⟩ := fullM z
    exact ⟨f x,mem_map_of_mem f hx,f y,mem_map_of_mem f hy,(map_mul f x y).symm⟩
  rcases compare_subgroups hp ha hc.le (show A ⊓ M ≤ A from inf_le_left) with h|h
  · exact h.trans inf_le_right
  have lt : C.map f < A.map f := by
    apply lt_of_le_not_ge (map_mono hc.le)
    intro ge
    apply hc.not_ge
    intro x hx
    obtain ⟨y,hy,ey⟩ := mem_map.mp (ge (mem_map_of_mem f hx))
    have hker : y⁻¹*x ∈ f.ker := MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,ey,inv_mul_cancel])
    have hv := h (show y⁻¹*x ∈ A ⊓ M from
      ⟨A.mul_mem (A.inv_mem (hc.le hy)) hx,hk' hker⟩)
    exact (C.mul_mem_cancel_left (C.inv_mem hy)).mp hv
  have he : (C.map f) ≤ M.map f := regular_simple (cyclic_image f ha) hf
    (maximal_image f hs hk' hm) (core_free f hs hk) (by rw [e]; exact cyclic_image f hb) lt
  exact (map_le_iff_le_comap.mp he).trans (comap_map_eq_self hk').le

end Gap.ChainAux
