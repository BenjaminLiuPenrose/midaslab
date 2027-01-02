module

public import Mathlib

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


abbrev Ch (G : Type*) [Group G] := { X : Subgroup G // X.Characteristic }

lemma stable (X : Ch G) (u : G ≃* G) {x : G} (h : x ∈ X.val) : u x ∈ X.val :=
  characteristic_iff_le_comap.mp X.property u h

def shear (f : H →* K) (hf : ∀ x y, Commute (f x) y) : H × K ≃* H × K where
  toFun a := (a.1, f a.1 * a.2)
  invFun a := (a.1, (f a.1)⁻¹ * a.2)
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,Prod.mk_mul_mk,mul_assoc]
    rw [(hf b.1 a.2).left_comm]

lemma coord (X Y : Ch G) (h : IsCompl X.val Y.val) :
    ∃ e : X.val × Y.val ≃* G, ∀ a b, e (a,b) = a.val * b.val := by
  have xc := X.property
  have yc := Y.property
  let f : X.val × Y.val →* G := {
    toFun := fun a => a.1.val * a.2.val
    map_one' := one_mul _
    map_mul' := by
      intro a b
      change (a.1.val*b.1.val)*(a.2.val*b.2.val) = _ * _
      have hc := commute_of_normal_of_disjoint X.val Y.val inferInstance inferInstance
        h.disjoint _ _ b.1.property a.2.property
      simp only [mul_assoc]
      rw [hc.left_comm] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    rintro ⟨a,b⟩ he
    change a.val * b.val = 1 at he
    have e := eq_inv_of_mul_eq_one_left he
    have u := disjoint_def.mp h.disjoint a.property (e.symm ▸ Y.val.inv_mem b.property)
    have v : b.val = 1 := by simpa [u] using he
    exact Prod.ext (Subtype.ext u) (Subtype.ext v)
  have sur : Function.Surjective f := by
    intro a
    have m : a ∈ X.val ⊔ Y.val := by rw [h.sup_eq_top]; trivial
    obtain ⟨x,hx,y,hy,e⟩ := mem_sup_of_normal_left.mp m
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),e⟩
  exact ⟨MulEquiv.ofBijective f ⟨inj,sur⟩, fun _ _ => rfl⟩

lemma preserved (X Y : Ch G) (h : IsCompl X.val Y.val)
    (r : G →* G) (hr : ∀ a b, Commute a b → Commute (r a) b) :
    ∀ a ∈ X.val, r a ∈ X.val := by
  have xc := X.property
  have yc := Y.property
  obtain ⟨e,he⟩ := coord X Y h
  let f := (MonoidHom.snd X.val Y.val).comp
    (e.symm.toMonoidHom.comp (r.comp X.val.subtype))
  have hf (x : X.val) (y : Y.val) : Commute (f x) y := by
    have c := commute_of_normal_of_disjoint X.val Y.val inferInstance inferInstance
      h.disjoint _ _ x.property y.property
    have s : e.symm y.val = (1,y) := e.symm_apply_eq.mpr (by rw [he]; simp)
    have t := (hr _ _ c).map e.symm
    rw [s] at t
    exact t.map (MonoidHom.snd ..)
  intro a ha
  let x : X.val := ⟨a,ha⟩
  have m : e (x,1) ∈ X.val := by rw [he]; simpa using ha
  have l := stable X ((e.symm.trans (shear f hf)).trans e) m
  change e (shear f hf (e.symm (e (x,1)))) ∈ X.val at l
  rw [e.symm_apply_apply] at l
  change e (x, f x * 1) ∈ X.val at l
  rw [mul_one, he] at l
  have v := (X.val.mul_mem_cancel_left x.property).mp l
  have u := disjoint_def.mp h.disjoint v (f x).property
  have z : (e.symm (r a)).2.val = 1 := u
  have d := he (e.symm (r a)).1 (e.symm (r a)).2
  rw [Prod.mk.eta,e.apply_symm_apply,z,mul_one] at d
  exact d.symm ▸ (e.symm (r a)).1.property

end CharProd
