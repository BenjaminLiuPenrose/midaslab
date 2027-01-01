module

public import GapProof.Count
public import GapProof.ChainQuot

@[expose] public section

/-!
# Monotonicity of permutability on a cyclic prime-power chain

A maximal subgroup containing the second factor contains every proper
subgroup of the first factor. Intersecting the first factor with that
maximal subgroup gives a smaller product to which induction applies.
-/

namespace Gap

open Subgroup
open scoped Pointwise Classical

namespace ChainAux
variable {G : Type} [Group G] {A B M : Subgroup G}

private theorem decomposition (h : Perm A B) {g : G} (hg : g ∈ A ⊔ B) :
    ∃ x ∈ A, ∃ y ∈ B, x*y=g := by
  rw [sup_eq_closure_mul] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact Set.mem_mul.mp hx
  | one => exact ⟨1,A.one_mem,1,B.one_mem,one_mul _⟩
  | mul x y _ _ ix iy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ix
    obtain ⟨c,hc,d,hd,rfl⟩ := iy
    have hbc : b*c ∈ (A : Set G) * (B : Set G) :=
      h.symm ▸ (Set.mem_mul.mpr ⟨b,hb,c,hc,rfl⟩ : b*c ∈ (B : Set G) * (A : Set G))
    obtain ⟨u,hu,v,hv,e⟩ := Set.mem_mul.mp hbc
    refine ⟨a*u,A.mul_mem ha hu,v*d,B.mul_mem hv hd,?_⟩
    rw [mul_assoc,← mul_assoc u,e,mul_assoc,mul_assoc]
  | inv x _ ix =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ix
    apply Set.mem_mul.mp
    rw [show (A:Set G)*(B:Set G) = (B:Set G)*(A:Set G) from h,mul_inv_rev]
    exact Set.mem_mul.mpr ⟨_,B.inv_mem hb,_,A.inv_mem ha,rfl⟩

/-- Dedekind's modular law for a permuting pair. -/
private theorem cut (h : Perm A B) (hb : B ≤ M) (hl : M ≤ A ⊔ B) :
    Perm (A ⊓ M) B := by
  have full (g : G) (hg : g ∈ M) : ∃ x ∈ A ⊓ M, ∃ y ∈ B, x*y=g := by
    obtain ⟨x,hx,y,hy,rfl⟩ := decomposition h (hl hg)
    exact ⟨x,⟨hx,(M.mul_mem_cancel_right (hb hy)).mp hg⟩,y,hy,rfl⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro g hg
    have hm : g ∈ M := Subgroup.mul_subset (show (↑(A ⊓ M) : Set G) ⊆ ↑M from inf_le_right)
      hb hg
    obtain ⟨x,hx,y,hy,e⟩ := full _ (M.inv_mem hm)
    exact Set.mem_mul.mpr ⟨_,B.inv_mem hy,_,(A ⊓ M : Subgroup G).inv_mem hx,
      by rw [← mul_inv_rev,e,inv_inv]⟩
  · intro g hg
    exact Set.mem_mul.mpr (full g (Subgroup.mul_subset hb
      (show (↑(A ⊓ M) : Set G) ⊆ ↑M from inf_le_right) hg))

private theorem descend [Finite G] {p : ℕ} [Fact p.Prime] {C : Subgroup G}
    (hp : IsPGroup p A) (ha : IsCyclic A) (hb : IsCyclic B)
    (h : Perm A B) (hc : C < A) (hne : ¬ A ≤ B) :
    ∃ D : Subgroup G, D < A ∧ C ≤ D ∧ Perm D B := by
  let L := A ⊔ B
  have hu : A ≤ L := le_sup_left
  have hv : B ≤ L := le_sup_right
  have hw := hc.le.trans hu
  have hbt : B.subgroupOf L ≠ ⊤ := fun he => hne (hu.trans (subgroupOf_eq_top.mp he))
  obtain ⟨M,hm,hmB⟩ := (eq_top_or_exists_le_coatom _).resolve_left hbt
  have hlt : C.subgroupOf L < A.subgroupOf L :=
    lt_of_le_not_ge (subgroupOf_mono L hc.le)
      (fun he => hc.not_ge (fun x hx => he (show (⟨x,hu hx⟩ : L) ∈ A.subgroupOf L from hx)))
  have full (g : L) : ∃ x ∈ A.subgroupOf L, ∃ y ∈ B.subgroupOf L, x*y=g := by
    obtain ⟨x,hx,y,hy,e⟩ := decomposition h g.property
    exact ⟨⟨x,hu hx⟩,hx,⟨y,hv hy⟩,hy,Subtype.ext e⟩
  have hmC := proper_le_maximal (hp.of_equiv (subgroupOfEquivOfLe hu).symm)
    ((subgroupOfEquivOfLe hu).isCyclic.mpr ha)
    ((subgroupOfEquivOfLe hv).isCyclic.mpr hb) full hm hmB hlt
  let N := M.map L.subtype
  have bn : B ≤ N :=
    fun b h => ⟨⟨b,hv h⟩,hmB (show (⟨b,hv h⟩ : L) ∈ B.subgroupOf L from h),rfl⟩
  have cn : C ≤ N :=
    fun c h => ⟨⟨c,hw h⟩,hmC (show (⟨c,hw h⟩ : L) ∈ C.subgroupOf L from h),rfl⟩
  have nl : N ≤ L := map_subtype_le _
  have an : ¬ A ≤ N := by
    intro he
    have full : L ≤ N := sup_le he bn
    apply hm.1
    apply top_unique
    intro x _
    obtain ⟨y,hy,e⟩ := mem_map.mp (full x.property)
    exact (show y=x from Subtype.ext e) ▸ hy
  exact ⟨A ⊓ N,lt_of_le_not_ge inf_le_left (fun ge => an (ge.trans inf_le_right)),
    le_inf hc.le cn,cut h bn nl⟩

end ChainAux

/-- If a cyclic p-subgroup permutes with a cyclic subgroup B, so do all
its subgroups. No nilpotence assumption is needed. -/
theorem perm_down {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {A B C : Subgroup G} (hp : IsPGroup p A) (ha : IsCyclic A) (hb : IsCyclic B)
    (h : Perm A B) (hc : C ≤ A) : Perm C B := by
  induction A using WellFoundedLT.induction with
  | ind A ih =>
    rcases hc.eq_or_lt with e|lt
    · exact e.symm ▸ h
    by_cases le : A ≤ B
    · have cb := hc.trans le
      refine Set.Subset.antisymm ?_ ?_
      · intro g hg
        exact Set.mem_mul.mpr ⟨g,Subgroup.mul_subset cb (Set.Subset.refl _) hg,1,C.one_mem,mul_one _⟩
      · intro g hg
        exact Set.mem_mul.mpr ⟨1,C.one_mem,g,Subgroup.mul_subset (Set.Subset.refl _) cb hg,one_mul _⟩
    obtain ⟨D,hd,c,perm⟩ := ChainAux.descend hp ha hb h lt le
    exact ih D hd (hp.to_le hd.le) (isCyclic_of_le hd.le) perm c

end Gap
