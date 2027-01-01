module

public import GapProof.Base

@[expose] public section

namespace Gap.Two

open Subgroup Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] {A B H M L : Subgroup G}

/-- Multiplication of the two cosets, stated in the ambient group. -/
structure Half (H M : Subgroup G) : Prop where
  le : M ≤ H
  mul : ∀ {a b : G}, a ∈ H → b ∈ H → (a*b ∈ M ↔ (a ∈ M ↔ b ∈ M))

theorem half_exists [Finite G] (hH : IsPGroup 2 H) (hA : A < H) :
    ∃ M, Half H M ∧ A ≤ M ∧ M < H := by
  have : Group.IsNilpotent H := hH.isNilpotent
  have ne : A.subgroupOf H ≠ ⊤ := fun e => hA.not_ge (subgroupOf_eq_top.mp e)
  obtain ⟨K,hK,hAK⟩ := (eq_top_or_exists_le_coatom _).resolve_left ne
  let M := K.map H.subtype
  have iff (a : H) : (a:G) ∈ M ↔ a ∈ K := by
    constructor
    · rintro ⟨b,hb,he⟩
      exact (H.subtype_injective he) ▸ hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  have le : M ≤ H := map_subtype_le _
  refine ⟨M, ⟨le,?_⟩,?_,lt_of_le_of_ne le ?_⟩
  · intro a b ha hb
    have eq := K.mul_mem_iff_of_index_two (hH.isCoatom_iff_index_eq_prime.mp hK)
      (a:=⟨a,ha⟩) (b:=⟨b,hb⟩)
    exact (iff (⟨a,ha⟩*⟨b,hb⟩)).trans
      (eq.trans (iff_congr (iff ⟨a,ha⟩).symm (iff ⟨b,hb⟩).symm))
  · exact fun a ha => (iff ⟨a,hA.le ha⟩).mpr (hAK (show (⟨a,hA.le ha⟩ : H) ∈ A.subgroupOf H from ha))
  · intro he
    apply hK.1
    exact top_unique (fun a _ => (iff a).mp (he.symm ▸ a.property))

def third (hm : Half H M) (hl : Half H L) : Subgroup G where
  carrier := {a | a ∈ H ∧ (a ∈ M ↔ a ∈ L)}
  one_mem' := ⟨H.one_mem,iff_of_true M.one_mem L.one_mem⟩
  inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1,by simpa only [inv_mem_iff] using ha.2⟩
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1,
    (hm.mul ha.1 hb.1).trans ((iff_congr ha.2 hb.2).trans (hl.mul ha.1 hb.1).symm)⟩

theorem mem_third (hm : Half H M) (hl : Half H L) {a : G} :
    a ∈ third hm hl ↔ a ∈ H ∧ (a ∈ M ↔ a ∈ L) := Iff.rfl

theorem third_le (hm : Half H M) (hl : Half H L) : third hm hl ≤ H := fun _ h => h.1

theorem perm_decompose (h : Perm A B) {g : G} (hg : g ∈ A ⊔ B) :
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

variable [Fintype (Subgroup G)]

theorem dissection (w : Subgroup G → ℚ) (hm : Half H M) (hl : Half H L) :
    D w M + D w L + D w (third hm hl) = D w H + 2 * D w (M ⊓ L) := by
  simp only [D,cyc,sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun C _ => ?_
  by_cases hc : IsCyclic C
  · obtain ⟨a,rfl⟩ := C.isCyclic_iff_exists_zpowers_eq.mp hc
    simp only [hc,and_true,zpowers_le,Subgroup.mem_inf,mem_third]
    by_cases h : a ∈ H
    · by_cases ha : a ∈ M <;> by_cases hb : a ∈ L <;> simp [ha,hb,h]; ring
    · simp [h,mt (@hm.le a) h,mt (@hl.le a) h]
  · simp [hc]

theorem Dgood (w : Subgroup G → ℚ) (hw : Rules w) (h : AllGood H) :
    D w H = (cyc H).card := by
  unfold D
  rw [sum_congr rfl (g:=fun _ => (1:ℚ)) (fun C hc => by
    obtain ⟨h1,h2⟩ := mem_cyc.mp hc
    rw [hw.good C h2 (h C h1 h2),sub_zero])]
  simp

theorem Dnonneg (w : Subgroup G → ℚ) (hw : Rules w) (K : Subgroup G) : 0 ≤ D w K := by
  by_cases h : AllGood K
  · rw [Dgood w hw h]
    positivity
  · exact le_of_eq (hw.total K h).symm

theorem cyc_lt (h : A < B) : (cyc A).card < (cyc B).card := by
  apply Finset.card_lt_card
  constructor
  · intro C hc
    exact mem_cyc.mpr ⟨(mem_cyc.mp hc).1.trans h.le,(mem_cyc.mp hc).2⟩
  · intro hs
    exact h.not_ge (fun x hx => zpowers_le.mp
      (mem_cyc.mp (hs (mem_cyc.mpr ⟨zpowers_le.mpr hx,isCyclic_zpowers x⟩))).1)

end Gap.Two
