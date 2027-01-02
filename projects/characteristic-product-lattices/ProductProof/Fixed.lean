module

public import ProductProof.Glue

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


def Fixed (A : Subgroup G) (M : Subgroup A) [M.Normal] : Prop :=
  ∀ (u : G ≃* G) (a : A), ∃ b : A, b.val = u a.val ∧
    QuotientGroup.mk' M b = QuotientGroup.mk' M a

def NoCommon (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ D : Glue H K, Fixed D.A D.M → Fixed D.B D.N →
    ∀ x : D.A, QuotientGroup.mk' D.M x = 1

namespace Glue

variable (D : Glue H K)

lemma partner (x : D.A) : ∃ y : D.B, D.related x y := by
  obtain ⟨y,e⟩ := QuotientGroup.mk'_surjective D.N (D.iso (QuotientGroup.mk' D.M x))
  exact ⟨y,e.symm⟩

lemma partner' (y : D.B) : ∃ x : D.A, D.related x y := by
  obtain ⟨x,e⟩ := QuotientGroup.mk'_surjective D.M (D.iso.symm (QuotientGroup.mk' D.N y))
  exact ⟨x,by rw [related,e,D.iso.apply_symm_apply]⟩

lemma fixed (hc : D.link.Characteristic) : Fixed D.A D.M ∧ Fixed D.B D.N := by
  constructor
  · intro u x
    obtain ⟨y,m⟩ := D.partner x
    have t : (u x.val,y.val) ∈ D.link :=
      characteristic_iff_le_comap.mp hc (u.prodCongr (MulEquiv.refl K))
        ((D.mem_link (x.val,y.val)).mpr ⟨x,y,m,rfl⟩)
    obtain ⟨a,b,r,e⟩ := (D.mem_link _).mp t
    have eq : b = y := Subtype.ext (Prod.mk.inj e).2
    subst b
    exact ⟨a,(Prod.mk.inj e).1,D.iso.injective (Eq.trans r (Eq.symm m))⟩
  · intro u y
    obtain ⟨x,m⟩ := D.partner' y
    have t : (x.val,u y.val) ∈ D.link :=
      characteristic_iff_le_comap.mp hc ((MulEquiv.refl H).prodCongr u)
        ((D.mem_link (x.val,y.val)).mpr ⟨x,y,m,rfl⟩)
    obtain ⟨a,b,r,e⟩ := (D.mem_link _).mp t
    have eq : a = x := Subtype.ext (Prod.mk.inj e).1
    subst a
    exact ⟨b,(Prod.mk.inj e).2,Eq.trans (Eq.symm r) m⟩

lemma char_of_fixed (d : Diagonal H K) (h : Fixed D.A D.M) (k : Fixed D.B D.N) :
    D.link.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro u a ha
  obtain ⟨x,y,r,rfl⟩ := (D.mem_link _).mp ha
  obtain ⟨v,w,l⟩ := d u
  obtain ⟨x',e,f⟩ := h v x
  obtain ⟨y',i,j⟩ := k w y
  change u (x.val,y.val) ∈ D.link
  rw [l,D.mem_link]
  exact ⟨x',y',by rw [related,f,j]; exact r,by rw [e,i]⟩

end Glue

theorem isomorphism [Finite H] [Finite K] :
    Nonempty (Ch (H × K) ≃o Ch H × Ch K) ↔ NoMix H K ∧ NoCommon H K := by
  rw [abstract_iff,← diagonal_iff]
  constructor
  · rintro ⟨d,s⟩
    refine ⟨d,?_⟩
    intro D h k x
    let X : Ch (H × K) := ⟨D.link,D.char_of_fixed d h k⟩
    obtain ⟨y,r⟩ := D.partner x
    have t : (x.val,y.val) ∈ X.val := (D.mem_link _).mpr ⟨x,y,r,rfl⟩
    rw [s X] at t
    have a : (x.val,1) ∈ D.link := t.1
    obtain ⟨b,c,m,e⟩ := (D.mem_link _).mp a
    have eb : b = x := Subtype.ext (Prod.mk.inj e).1
    have ec : c = 1 := Subtype.ext (Prod.mk.inj e).2
    apply D.iso.injective
    rw [map_one]
    rw [Glue.related,eb,ec,map_one] at m
    exact m
  · rintro ⟨d,h⟩
    refine ⟨d,fun X => le_antisymm ?_ (box_le X)⟩
    obtain ⟨D,he⟩ := Glue.encode X.val
    have c : D.link.Characteristic := by rw [he]; exact X.property
    have v := D.fixed c
    have i := h D v.1 v.2
    intro t ht
    rw [← he] at ht
    obtain ⟨x,y,m,rfl⟩ := (D.mem_link _).mp ht
    rw [Glue.related,i x,map_one] at m
    have a : (x.val,1) ∈ X.val := by
      rw [← he,D.mem_link]
      exact ⟨x,1,by rw [Glue.related,i x,map_one,map_one],rfl⟩
    have b : (1,y.val) ∈ X.val := by
      rw [← he,D.mem_link]
      exact ⟨1,y,by rw [Glue.related,i,map_one]; exact m,rfl⟩
    exact ⟨a,b⟩

end CharProd
