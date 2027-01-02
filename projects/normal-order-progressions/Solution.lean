module
public import ProgressionProof.Shape
@[expose] public section
open Subgroup
namespace NormalAP
variable {G : Type*} [Group G] [Finite G]

lemma two_sizes [Nontrivial G] (h : Shape G) (A B : Mid G)
    (lt : Nat.card A.val < Nat.card B.val) : Progression G := by
  have ab : A ≠ B := by rintro rfl; omega
  have eq := h.2 A B lt
  have one := A.property.2.2
  refine ⟨Nat.card A.val - 1,2,by omega,fun m => ?_⟩
  rw [spectrum]
  constructor
  · rintro (rfl | ⟨X,rfl⟩)
    · exact ⟨0,by decide,by simp⟩
    by_cases e : A = X
    · subst X; exact ⟨1,by decide,by omega⟩
    have same := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A.val))
      ((join_size A.property.1 (h.1 A X e)).trans (join_size A.property.1 (h.1 A B ab)).symm)
    exact ⟨2,by decide,by omega⟩
  · rintro ⟨i,l,rfl⟩
    interval_cases i
    · exact .inl (by simp)
    · exact .inr ⟨A,by omega⟩
    · exact .inr ⟨B,by omega⟩

theorem classification [Nontrivial G] : Progression G ↔ Shape G := by
  refine ⟨forward,fun h => ?_⟩
  by_cases d : ∃ A B : Mid G, Nat.card A.val < Nat.card B.val
  · obtain ⟨A,B,l⟩ := d
    exact two_sizes h A B l
  push Not at d
  by_cases g : Nonempty (Mid G)
  · obtain ⟨A⟩ := g
    have one := A.property.2.2
    refine ⟨Nat.card A.val-1,1,by omega,fun m => ?_⟩
    rw [spectrum]
    constructor
    · rintro (rfl|⟨X,rfl⟩)
      · exact ⟨0,by decide,by simp⟩
      have eq := le_antisymm (d A X) (d X A)
      exact ⟨1,by decide,by omega⟩
    · rintro ⟨i,l,rfl⟩
      interval_cases i
      · exact .inl (by simp)
      · exact .inr ⟨A,by omega⟩
  · refine ⟨1,0,by decide,fun m => ?_⟩
    rw [spectrum]
    constructor
    · rintro (rfl|⟨A,_⟩)
      · exact ⟨0,by decide,rfl⟩
      · exact (g ⟨A⟩).elim
    · rintro ⟨i,l,e⟩
      exact .inl (by omega)

/-- The empty set is excluded by the nonempty-progression convention. -/
theorem all_groups : Progression G ↔ Nontrivial G ∧ Shape G := by
  constructor
  · intro h
    have nt : Nontrivial G := by
      obtain ⟨d,k,_,e⟩ := h
      obtain ⟨A,_,a,_⟩ := (e 1).mpr ⟨0,by omega,by simp⟩
      apply not_subsingleton_iff_nontrivial.mp
      intro hs
      apply a
      apply top_unique
      intro x _
      rw [Subsingleton.elim x (1 : G)]
      exact A.one_mem
    exact ⟨nt,forward h⟩
  · rintro ⟨nt,h⟩
    exact classification.mpr h

end NormalAP
