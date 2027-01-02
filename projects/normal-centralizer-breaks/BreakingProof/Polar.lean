module
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section
namespace NormalBreak
open Subgroup

variable {G : Type*} [Group G] {S T : Set G} {A B : Subgroup G} {x y : G}

def polar (S : Set G) : Subgroup G := centralizer (normalClosure S : Set G)
def row (x : G) : Subgroup G := polar {x}

theorem row_iff : y ∈ row x ↔ ∀ g : G, (g * x * g⁻¹) * y = y * (g * x * g⁻¹) := by
  unfold row polar normalClosure
  rw [centralizer_closure, mem_centralizer_iff]
  simp [Group.conjugatesOfSet, conjugatesOf, isConj_iff]

theorem anti (h : S ⊆ T) : polar T ≤ polar S :=
  centralizer_le (normalClosure_mono h)

theorem adj : S ⊆ polar T ↔ T ⊆ polar S := by
  have aux : ∀ U V : Set G, U ⊆ polar V → V ⊆ polar U := by
    intro U V h
    have h' : normalClosure U ≤ centralizer (normalClosure V : Set G) :=
      normalClosure_le_normal h
    exact Set.Subset.trans subset_normalClosure (le_centralizer_iff.mp h')
  exact ⟨aux S T, aux T S⟩

theorem extn (S : Set G) : S ⊆ polar (polar S : Set G) := adj.mpr le_rfl

theorem mem_polar : x ∈ polar S ↔ S ⊆ row x := by
  exact Set.singleton_subset_iff.symm.trans adj

theorem symm : x ∈ row y ↔ y ∈ row x := by
  change x ∈ polar {y} ↔ _
  exact mem_polar.trans Set.singleton_subset_iff

theorem rows : x ∈ polar S ↔ ∀ y ∈ S, x ∈ row y := by
  rw [mem_polar]
  exact ⟨fun h y hy => symm.mpr (h hy), fun h y hy => symm.mp (h y hy)⟩

def Member (A : Subgroup G) : Prop := ∃ S : Set G, A = polar S

theorem member_iff : Member A ↔ ∃ H : Subgroup G, H.Normal ∧ A = centralizer (H : Set G) := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨normalClosure S, inferInstance, rfl⟩
  · rintro ⟨H, h, rfl⟩
    refine ⟨H, le_antisymm (centralizer_le ?_) (centralizer_le subset_normalClosure)⟩
    exact normalClosure_le_normal (N := H) (Set.Subset.refl _)

theorem Member.closed (h : Member A) : polar (polar (A : Set G) : Set G) = A := by
  obtain ⟨S,rfl⟩ := h
  exact le_antisymm (anti (extn S)) (extn _)

theorem Member.hull (h : Member A) (hs : S ⊆ A) :
    polar (polar S : Set G) ≤ A := by
  exact (anti (anti hs)).trans h.closed.le

def Cut (A : Subgroup G) : Prop := Member A ∧ ∀ B, Member B → A ≤ B ∨ B ≤ A

theorem Cut.dual (h : Cut A) : Cut (polar (A : Set G)) := by
  refine ⟨⟨_,rfl⟩, fun B hB => ?_⟩
  rcases h.2 _ ⟨(B : Set G),rfl⟩ with h' | h'
  · exact .inr ((extn (B : Set G)).trans (anti h'))
  · exact .inl ((anti h').trans hB.closed.le)

theorem cut_of_rows (ha : Member A) (h : ∀ x : G, A ≤ row x ∨ row x ≤ A) : Cut A := by
  refine ⟨ha, ?_⟩
  rintro _ ⟨S,rfl⟩
  by_cases hs : ∀ x ∈ S, A ≤ row x
  · exact .inl fun y hy => rows.mpr fun x hx => hs x hx hy
  · push Not at hs
    obtain ⟨x,hx,h'⟩ := hs
    exact .inr ((anti (Set.singleton_subset_iff.mpr hx)).trans ((h x).resolve_left h'))

end NormalBreak
