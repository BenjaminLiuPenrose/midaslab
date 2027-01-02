module
public import CoverProof.Split

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {C Q : Type*} [Group C] [Group Q] {c : C}
omit [Finite G]
section
variable (hc : Subgroup.zpowers c = ⊤)
include hc

theorem cyclic_lift (x : Q) (hx : x ^ orderOf c = 1) :
    ∃ g : C →* Q, g c = x := by
  let p := zpowersHom C c
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨i,hi⟩ := (Subgroup.eq_top_iff' _).mp hc y
    exact ⟨Multiplicative.ofAdd i,hi⟩
  obtain ⟨u,hu⟩ := hp.hasRightInverse
  have le : p.ker ≤ (zpowersHom Q x).ker := by
    unfold p
    rw [zpowersHom_ker_eq,Subgroup.zpowers_le,MonoidHom.mem_ker,zpowersHom_apply]
    simpa using hx
  refine ⟨MonoidHom.liftOfRightInverse p u hu ⟨_,le⟩,?_⟩
  have h := MonoidHom.liftOfRightInverse_comp_apply p u hu
    (⟨_,le⟩ : {g : Multiplicative ℤ →* Q // p.ker ≤ g.ker}) (Multiplicative.ofAdd 1)
  have he : p (Multiplicative.ofAdd 1) = c := by simp [p]
  rw [he] at h
  simpa using h

def Accept (d : ℕ) (R S : Subgroup Q) (x : Q) :=
  x^d = 1 ∧ (∀ a ∈ R, Commute a x) ∧ R ⊔ Subgroup.zpowers x = S

def left (g : G × C →* Q) := g.comp (MonoidHom.inl G C)

theorem range_split (g : G × C →* Q) :
    Accept (orderOf c) (left g).range g.range (g (1,c)) := by
  refine ⟨?_,?_,?_⟩
  · rw [← map_pow,Prod.pow_mk,one_pow,pow_orderOf_eq_one]
    exact g.map_one
  · rintro _ ⟨a,rfl⟩
    change g (a,1) * _ = _ * g (a,1)
    rw [← map_mul,← map_mul]
    simp
  · apply le_antisymm
    · refine sup_le ?_ (Subgroup.zpowers_le.mpr ⟨_,rfl⟩)
      rintro _ ⟨a,rfl⟩
      exact ⟨(a,1),rfl⟩
    · rintro _ ⟨⟨a,b⟩,rfl⟩
      obtain ⟨i,rfl⟩ := (Subgroup.eq_top_iff' _).mp hc b
      rw [show (a,c^i) = (a,(1:C)) * (1,c)^i by simp, map_mul,map_zpow]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (show g (a,1) ∈ (left g).range from ⟨a,rfl⟩))
        (Subgroup.mem_sup_right (show g (1,c) ^ i ∈ Subgroup.zpowers (g (1,c)) from ⟨i,rfl⟩))

theorem unique_ext {f g : G × C →* Q} (h : left f = left g) (hx : f (1,c) = g (1,c)) :
    f = g := by
  ext ⟨a,b⟩
  have he : f (a,1) = g (a,1) := DFunLike.congr_fun h a
  obtain ⟨i,rfl⟩ := (Subgroup.eq_top_iff' _).mp hc b
  rw [show (a,c^i) = (a,(1:C)) * (1,c)^i by simp, map_mul,map_mul,map_zpow,map_zpow,he,hx]

theorem extend (f : G →* Q) (x : Q) (h : x^orderOf c = 1)
    (hf : ∀ a ∈ f.range, Commute a x) :
    ∃ g : G × C →* Q, left g = f ∧ g (1,c) = x := by
  obtain ⟨t,ht⟩ := cyclic_lift hc x h
  have comm : ∀ a b, Commute (f a) (t b) := by
    intro a b
    obtain ⟨i,rfl⟩ := (Subgroup.eq_top_iff' _).mp hc b
    rw [map_zpow,ht]
    exact (hf _ ⟨a,rfl⟩).zpow_right _
  refine ⟨f.noncommCoprod t comm,?_,?_⟩
  · ext a
    change f a * t 1 = f a
    simp
  · change f 1 * t c = x
    simp [ht]

end

end
end SubCovers
