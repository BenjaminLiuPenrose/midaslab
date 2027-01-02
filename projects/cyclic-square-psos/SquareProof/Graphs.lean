module
public import Mathlib

@[expose] public section
namespace Square
open Subgroup
noncomputable section
open scoped Classical

variable {G : Type*} [CommGroup G]

def left (S : Subgroup (G × G)) := S.map (MonoidHom.fst G G)
def vert (S : Subgroup (G × G)) := S.comap (MonoidHom.inr G G)

lemma mem_left (S : Subgroup (G × G)) (x : G) :
    x ∈ left S ↔ ∃ y : G, (x,y) ∈ S := by
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    exact ⟨v,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(x,y),h,rfl⟩

lemma size (S : Subgroup (G × G)) :
    Nat.card S = Nat.card (left S) * Nat.card (vert S) := by
  let f := (MonoidHom.fst G G).comp S.subtype
  have hr : f.range = left S := by
    ext x
    constructor
    · rintro ⟨⟨z,h⟩,rfl⟩
      exact ⟨z,h,rfl⟩
    · rintro ⟨z,h,rfl⟩
      exact ⟨⟨z,h⟩,rfl⟩
  let e : vert S ≃ f.ker := {
    toFun := fun y => ⟨⟨(1,y), y.property⟩,rfl⟩
    invFun := fun z => ⟨z.val.val.2, by
      change (1,z.val.val.2) ∈ S
      have h : z.val.val.1 = 1 := z.property
      rw [← h]
      exact z.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext
      (show z.val.val.1 = 1 from z.property).symm rfl)) }
  rw [← card_ker_mul_card_range f, hr, Nat.card_congr e, mul_comm]

variable (A B : Subgroup G)

def pull (f : A →* G ⧸ B) : Subgroup (G × G) where
  carrier := {z | ∃ h : z.1 ∈ A, f ⟨z.1,h⟩ = QuotientGroup.mk' B z.2}
  one_mem' := ⟨A.one_mem, (map_one f).trans (map_one (QuotientGroup.mk' B)).symm⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨A.mul_mem hx hy, (map_mul f ⟨_,hx⟩ ⟨_,hy⟩).trans
      ((congrArg₂ (· * ·) ex ey).trans (map_mul (QuotientGroup.mk' B) _ _).symm)⟩
  inv_mem' := by
    rintro x ⟨hx,ex⟩
    exact ⟨A.inv_mem hx, (map_inv f ⟨_,hx⟩).trans
      ((congrArg Inv.inv ex).trans (map_inv (QuotientGroup.mk' B) _).symm)⟩

lemma pull_spec (f : A →* G ⧸ B) :
    left (pull A B f) = A ∧ vert (pull A B f) = B := by
  constructor
  · ext x
    rw [mem_left]
    constructor
    · rintro ⟨_,h,_⟩
      exact h
    · intro h
      obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective B (f ⟨x,h⟩)
      exact ⟨y,h,hy.symm⟩
  · ext y
    change (∃ h : (1:G) ∈ A, f ⟨1,h⟩ = QuotientGroup.mk' B y) ↔ _
    constructor
    · rintro ⟨h,e⟩
      exact (QuotientGroup.eq_one_iff _).mp (e.symm.trans (map_one f))
    · intro h
      exact ⟨A.one_mem, (map_one f).trans ((QuotientGroup.eq_one_iff _).mpr h).symm⟩

abbrev Layer := {S : Subgroup (G × G) // left S = A ∧ vert S = B}

def graphEquiv : (A →* G ⧸ B) ≃ Layer A B :=
  Equiv.ofBijective (fun f => ⟨pull A B f,pull_spec A B f⟩) (by
    constructor
    · intro f g h
      have he : pull A B f = pull A B g := congrArg Subtype.val h
      ext x
      obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective B (f x)
      have hm : (x.val,y) ∈ pull A B g := he ▸
        (show (x.val,y) ∈ pull A B f from ⟨x.property,hy.symm⟩)
      obtain ⟨_,e⟩ := hm
      exact hy.symm.trans e.symm
    · rintro ⟨S,ha,hb⟩
      subst A B
      choose t ht using fun x : left S => (mem_left S x.val).mp x.property
      let q := QuotientGroup.mk' (vert S)
      have unique (x : left S) (y : G) (h : (x.val,y) ∈ S) :
          q (t x) = q y := by
        apply QuotientGroup.eq.mpr
        change (1, (t x)⁻¹ * y) ∈ S
        simpa using S.mul_mem (S.inv_mem (ht x)) h
      let f : left S →* G ⧸ vert S := {
        toFun := fun x => q (t x)
        map_one' := (unique 1 1 S.one_mem).trans (map_one q)
        map_mul' := fun x y => (unique (x*y) (t x * t y)
          (S.mul_mem (ht x) (ht y))).trans (map_mul q _ _) }
      refine ⟨f,Subtype.ext ?_⟩
      change pull _ _ f = S
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,e⟩
        have h : (1,(t ⟨x,hx⟩)⁻¹*y) ∈ S := QuotientGroup.eq.mp e
        simpa using S.mul_mem (ht ⟨x,hx⟩) h
      · intro h
        exact ⟨(mem_left S x).mpr ⟨y,h⟩,unique _ y h⟩)

end
end Square
