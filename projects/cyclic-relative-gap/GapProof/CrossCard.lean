module

public import GapProof.Base

@[expose] public section

namespace Gap.Cross

open Subgroup
open scoped Pointwise Classical

variable {G : Type} [Group G] {A B H : Subgroup G}

theorem sup_of_perm (h : Perm A B) : ((A ⊔ B : Subgroup G) : Set G) = A * B := by
  change (A : Set G) * (B : Set G) = (B : Set G) * A at h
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
theorem card_prod (h : (H:Set G) = A * B) :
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

variable [Finite G]

omit [Finite G] in
theorem card_join (hn : B ≤ normalizer A) (hc : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (A ⊔ B : Subgroup G) = Nat.card A * Nat.card B := by
  have h := card_prod (coe_mul_of_right_le_normalizer_left A B hn)
  rw [(disjoint_of_coprime_natCard hc).eq_bot,card_bot,mul_one] at h
  exact h

theorem cyclic_le (h : IsCyclic H) (ha : A ≤ H) (hb : B ≤ H)
    (hd : Nat.card A ∣ Nat.card B) : A ≤ B := by
  have e : Nat.card (A.subgroupOf H) ∣ Nat.card (B.subgroupOf H) := by
    rwa [Nat.card_congr (subgroupOfEquivOfLe ha).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hb).toEquiv]
  exact fun x hx => (IsCyclic.subgroup_le_iff_card_dvd.mpr e)
    (show (⟨x,ha hx⟩ : H) ∈ A.subgroupOf H from hx)


theorem absorb {n : ℕ} (ha : A ≤ H) (hb : B ≤ H) (he : Nat.card H = n * Nat.card B)
    (hc : n.Coprime (Nat.card B)) (hp : Perm A B) (hd : Nat.card B ∣ Nat.card A) :
    B ≤ A := by
  have hm : Nat.card B * Nat.card B ∣ Nat.card H * Nat.card (A ⊓ B : Subgroup G) := by
    have d := Nat.mul_dvd_mul_right hd (Nat.card B)
    rw [← card_prod (sup_of_perm hp)] at d
    exact d.trans (Nat.mul_dvd_mul_right (card_dvd_of_le (sup_le ha hb)) _)
  rw [he, Nat.mul_comm n, mul_assoc] at hm
  have di := hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hm)
  exact (inf_eq_right.mp (eq_of_le_of_card_ge inf_le_right
     (Nat.le_of_dvd Nat.card_pos di))).trans le_rfl

/-- If the chosen subgroup reaches past the maximal subgroup of the second factor,
its order is divisible by the full order of that factor. -/
theorem projects {X D : Subgroup G} (hn : B ≤ normalizer A)
    (hc : (Nat.card A).Coprime (Nat.card B))
    (hm : ∀ S < B, S ≤ D)
    (hx : X ≤ A ⊔ B) (ho : ¬ X ≤ A ⊔ D) : Nat.card B ∣ Nat.card X := by
  have goal : B ≤ A ⊔ X := by
    by_contra hh
    have hsmall := hm (B ⊓ (A ⊔ X)) (lt_of_le_not_ge inf_le_left (fun h => hh (le_trans h inf_le_right)))
    apply ho
    intro x hx'
    have e : x ∈ ((A ⊔ B : Subgroup G) : Set G) := hx hx'
    rw [coe_mul_of_right_le_normalizer_left A B hn] at e
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp e
    have ha' : a ∈ (A ⊔ X : Subgroup G) := (le_sup_left : A ≤ A ⊔ X) ha
    have hb' : b ∈ (A ⊔ X : Subgroup G) :=
      ((A ⊔ X : Subgroup G).mul_mem_cancel_left ha').mp ((le_sup_right : X ≤ A ⊔ X) hx')
    exact (A ⊔ D : Subgroup G).mul_mem ((le_sup_left : A ≤ A ⊔ D) ha) ((le_sup_right : D ≤ A ⊔ D) (hsmall ⟨hb,hb'⟩))
  have eq : A ⊔ X = A ⊔ B := le_antisymm (sup_le le_sup_left hx) (sup_le le_sup_left goal)
  have hn' : X ≤ normalizer A := hx.trans (sup_le le_normalizer hn)
  have e := card_prod (coe_mul_of_right_le_normalizer_left A X hn')
  rw [eq,card_join hn hc,mul_assoc] at e
  exact dvd_of_mul_right_eq _ (Nat.eq_of_mul_eq_mul_left Nat.card_pos e)

end Gap.Cross
