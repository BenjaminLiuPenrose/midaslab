module

public import Mathlib

@[expose] public section

namespace Rel

open Subgroup
open scoped Pointwise Classical

-- The two counting lemmas are adapted from MidasLab's GapProof.CrossCard.
variable {G : Type} [Group G] {A B H : Subgroup G}

private theorem join_of_perm (h : (A : Set G) * B = (B : Set G) * A) : ((A ⊔ B : Subgroup G) : Set G) = A * B := by
  rw [sup_eq_closure_mul]
  apply Set.Subset.antisymm _ Subgroup.subset_closure
  intro x hx
  induction hx using closure_induction'' with
  | mem _ hx => exact hx
  | one => exact Set.mem_mul.mpr ⟨1,A.one_mem,1,B.one_mem,mul_one _⟩
  | inv_mem x hx =>
    rw [h]
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
    exact Set.mem_mul.mpr ⟨_,B.inv_mem hb,_,A.inv_mem ha,(mul_inv_rev a b).symm⟩
  | mul x y _ _ hx hy =>
    have he : ((A:Set G)*B)*((A:Set G)*B) = (A:Set G)*B := by
      rw [← mul_assoc,mul_assoc (A:Set G),← h,← mul_assoc]
      simp [mul_assoc]
    exact he ▸ Set.mul_mem_mul hx hy

/-- Count decompositions of each product by the intersection of the factors. -/
private theorem joint_card (h : (H:Set G) = A * B) :
    Nat.card H * Nat.card (A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  let f : A × B → H := fun z =>
    ⟨z.1.val * z.2.val, by rw [← SetLike.mem_coe,h]; exact Set.mul_mem_mul z.1.property z.2.property⟩
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨x,hx,y,hy,e⟩ := Set.mem_mul.mp (h ▸ z.property : z.val ∈ (A:Set G)*B)
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩), Subtype.ext e⟩
  have fibers (z : H) : Nonempty ({t // f t = z} ≃ ↥(A ⊓ B : Subgroup G)) := by
    obtain ⟨⟨a,b⟩,rfl⟩ := sur z
    refine ⟨Equiv.symm (Equiv.ofBijective
      (fun t : ↥(A ⊓ B : Subgroup G) =>
        (⟨(⟨a.val * t.val,A.mul_mem a.property t.property.1⟩,
           ⟨t.val⁻¹ * b.val,B.mul_mem (B.inv_mem t.property.2) b.property⟩),
           Subtype.ext (show a.val * t.val * (t.val⁻¹ * b.val) = a.val * b.val by
             simp [mul_assoc])⟩ : {u // f u = f (a,b)})) ⟨?_,?_⟩)⟩
    · exact fun u v huv => Subtype.ext (mul_left_cancel (show a.val*u.val = a.val*v.val from
        congrArg (fun t => t.val.1.val) huv))
    · rintro ⟨⟨x,y⟩,he⟩
      have e : x.val * y.val = a.val * b.val := congrArg Subtype.val he
      have e' : a.val⁻¹ * x.val = b.val * y.val⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq,mul_assoc,e,inv_mul_cancel_left]
      refine ⟨⟨a.val⁻¹ * x.val,A.mul_mem (A.inv_mem a.property) x.property,
          e'.symm ▸ B.mul_mem b.property (B.inv_mem y.property)⟩,
        Subtype.ext (Prod.ext (Subtype.ext (mul_inv_cancel_left _ _)) (Subtype.ext ?_))⟩
      change (a.val⁻¹ * x.val)⁻¹ * b.val = y.val
      rw [e',mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  rw [← Nat.card_prod,← Nat.card_prod]
  exact Nat.card_congr (((Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongrRight (fun z => (fibers z).some.symm))).trans (Equiv.sigmaFiberEquiv f))

/-- In the product AB, each B-conjugate of A permutes with A. Their join
has order dividing |AB|, so coprimality forces that conjugate to lie in A. -/
theorem preserves {G : Type} [Group G] [Finite G] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (ne : p ≠ q) (A B : Subgroup G)
    (hp : IsPGroup p A) (hq : IsPGroup q B)
    (good : ∀ Y : Subgroup G, (A : Set G) * (Y : Set G) = (Y : Set G) * (A : Set G)) :
    B ≤ Subgroup.normalizer A := by
  have hc := IsPGroup.coprime_card_of_ne p q ne A B hp hq
  have hab := joint_card (join_of_perm (good B))
  rw [(disjoint_of_coprime_natCard hc).eq_bot, card_bot, mul_one] at hab
  rw [le_normalizer_iff]
  intro b hb
  let C := A.map (MulAut.conj b).toMonoidHom
  have he : Nat.card C = Nat.card A :=
    card_map_of_injective (f := (MulAut.conj b).toMonoidHom) (MulAut.conj b).injective
  have hin : C ≤ A ⊔ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have h : b ∈ (A ⊔ B : Subgroup G) := (le_sup_right : B ≤ A ⊔ B) hb
    exact (A ⊔ B : Subgroup G).mul_mem
      ((A ⊔ B : Subgroup G).mul_mem h ((le_sup_left : A ≤ A ⊔ B) hx))
      ((A ⊔ B : Subgroup G).inv_mem h)
  have hm := Nat.mul_dvd_mul_right
    (card_dvd_of_le (sup_le (le_sup_left : A ≤ A ⊔ B) hin)) (Nat.card (A ⊓ C : Subgroup G))
  rw [joint_card (join_of_perm (good C)), hab, mul_assoc, he] at hm
  have hi := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hm)
  have hs : A ⊓ C = C := eq_of_le_of_card_ge inf_le_right
    (he ▸ Nat.le_of_dvd Nat.card_pos hi)
  intro a ha
  exact (inf_eq_right.mp hs) (mem_map.mpr ⟨a, ha, rfl⟩)

end Rel
