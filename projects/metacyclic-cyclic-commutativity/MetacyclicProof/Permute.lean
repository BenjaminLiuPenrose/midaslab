module
public import Mathlib

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

def Perm (A B : Subgroup G) : Prop :=
  (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)

def pair (x y : G) : Set G := (zpowers x : Set G) * (zpowers y : Set G)

def cross (x y : G) := x*y/(y*x)

variable {x y : G}

theorem natPower {a : G} (h : a ∈ zpowers x) : ∃ i : ℕ, x^i = a :=
  (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr h)

theorem pair_subgroup (h : Perm (zpowers x) (zpowers y)) :
    ∃ H : Subgroup G, (H : Set G) = pair x y ∧ x ∈ H ∧ y ∈ H := by
  let H : Subgroup G := {
    carrier := pair x y
    one_mem' := ⟨1,one_mem _,1,one_mem _,one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      have hbc : b*c ∈ pair x y := by
        unfold pair
        rw [show (zpowers x : Set G) * (zpowers y : Set G) = _ from h]
        exact ⟨b,hb,c,hc,rfl⟩
      obtain ⟨e,he,f,hf,ef⟩ := hbc
      refine ⟨a*e,mul_mem ha he,f*d,mul_mem hf hd,?_⟩
      dsimp only at ef ⊢
      rw [mul_assoc a e,← mul_assoc e,ef]; simp only [mul_assoc]
    inv_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      unfold pair
      change (a*b)⁻¹ ∈ (zpowers x : Set G) * (zpowers y : Set G)
      rw [show (zpowers x : Set G) * (zpowers y : Set G) = _ from h]
      exact ⟨b⁻¹,inv_mem hb,a⁻¹,inv_mem ha,(mul_inv_rev _ _).symm⟩ }
  exact ⟨H,rfl,⟨x,mem_zpowers x,1,one_mem _,mul_one _⟩,
    ⟨1,one_mem _,y,mem_zpowers y,one_mul _⟩⟩

theorem swap_of_cover {C : Subgroup G} [C.Normal]
    (hc : cross x y ∈ C) (cover : (C : Set G) ⊆ pair x y) :
    Perm (zpowers x) (zpowers y) := by
  let f := QuotientGroup.mk' C
  have comm : Commute (f x) (f y) := by
    change f x * f y = f y * f x
    rw [← map_mul,← map_mul]
    exact QuotientGroup.eq_iff_div_mem.mpr hc
  have sub : pair y x ⊆ pair x y := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    have he : Commute (f b) (f a) := by
      obtain ⟨i,rfl⟩ := natPower ha
      obtain ⟨j,rfl⟩ := natPower hb
      rw [map_pow,map_pow]
      exact comm.pow_pow _ _
    have hk : b⁻¹*(a*b)*a⁻¹ ∈ C := by
      apply (QuotientGroup.eq_one_iff _).mp
      change f _ = 1
      rw [map_mul,map_mul,map_mul,map_inv,map_inv,← he.eq]
      group
    obtain ⟨u,hu,v,hv,eq⟩ := cover hk
    refine ⟨b*u,mul_mem hb hu,v*a,mul_mem hv ha,?_⟩
    dsimp only at eq ⊢
    rw [mul_assoc b,← mul_assoc u,eq]
    group
  refine Set.Subset.antisymm ?_ sub
  rintro _ ⟨a,ha,b,hb,rfl⟩
  obtain ⟨u,hu,v,hv,eq⟩ := sub (show b⁻¹*a⁻¹ ∈ pair y x from
    ⟨_,inv_mem hb,_,inv_mem ha,rfl⟩)
  exact ⟨v⁻¹,inv_mem hv,u⁻¹,inv_mem hu,by dsimp only at eq ⊢; rw [← mul_inv_rev,eq];simp⟩

end
end MetaCsd
