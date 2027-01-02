module
public import ProgressionProof.Bound
@[expose] public section
open Subgroup
namespace NormalAP
variable {G : Type*} [Group G] [Finite G]

abbrev Mid (G : Type*) [Group G] :=
  {A : Subgroup G // A.Normal ∧ A ≠ ⊤ ∧ 1 < Nat.card A}
def Shape (G : Type*) [Group G] : Prop :=
  (∀ A B : Mid G, A ≠ B → IsCompl A.val B.val) ∧
  (∀ A B : Mid G, Nat.card A.val < Nat.card B.val →
    2 * Nat.card A.val = Nat.card B.val + 1)

lemma spectrum [Nontrivial G] (m : ℕ) :
    Occurs G m ↔ m = 1 ∨ ∃ A : Mid G, Nat.card A.val = m := by
  constructor
  · rintro ⟨A,n,t,rfl⟩
    have := Nat.card_pos (α := A)
    by_cases e : Nat.card A = 1
    · exact .inl e
    · exact .inr ⟨⟨A,n,t,by omega⟩,rfl⟩
  · rintro (rfl|⟨A,rfl⟩)
    · exact ⟨⊥,inferInstance,bot_ne_top,card_bot⟩
    · exact ⟨A.val,A.property.1,A.property.2.1,rfl⟩

lemma height (rel : ∀ A B : Mid G, Nat.card A.val < Nat.card B.val →
    2 * Nat.card A.val = Nat.card B.val + 1) : Shape G := by
  have anti (A B : Mid G) (l : A.val ≤ B.val) : A = B := by
    by_contra ne
    have lt := card_lt_of_lt (lt_of_le_of_ne l (fun e => ne (Subtype.ext e)))
    have h := rel A B lt
    have d := card_dvd_of_le l
    have o : Nat.card A.val ∣ 1 := by
      have r : Nat.card A.val ∣ Nat.card B.val + 1 := h ▸ (dvd_mul_left _ 2)
      exact (Nat.dvd_add_right d).mp r
    exact A.property.2.2.not_ge (Nat.le_of_dvd Nat.one_pos o)
  refine ⟨fun A B ne => ?_,rel⟩
  constructor
  · apply disjoint_iff.mpr
    by_contra e
    let I := A.val ⊓ B.val
    have p := Nat.card_pos (α := I)
    have q : Nat.card I ≠ 1 := fun h => e (card_eq_one.mp h)
    have n := A.property.1
    have m := B.property.1
    let U : Mid G := ⟨I,inferInstance,fun h => A.property.2.1
      (top_unique (h.ge.trans inf_le_left)),by omega⟩
    exact ne ((anti U A inf_le_left).symm.trans (anti U B inf_le_right))
  · apply codisjoint_iff.mpr
    by_contra e
    let U : Mid G := ⟨_,normalJoin A.property.1 B.property.1,e,
      A.property.2.2.trans_le (card_le_of_le le_sup_left)⟩
    exact ne ((anti A U le_sup_left).trans (anti B U le_sup_right).symm)

lemma forward [Nontrivial G] (h : Progression G) : Shape G := by
  obtain ⟨d,k,hd,e⟩ := h
  have l := length_bound hd e
  apply height
  intro A B hab
  obtain ⟨i,hi,ei⟩ := (e _).mp ((spectrum _).mpr (.inr ⟨A,rfl⟩))
  obtain ⟨j,hj,ej⟩ := (e _).mp ((spectrum _).mpr (.inr ⟨B,rfl⟩))
  have a := A.property.2.2
  have b := B.property.2.2
  have t : i < j := lt_of_not_ge (fun f => by
    have := Nat.mul_le_mul_right d f
    omega)
  have g : i ≠ 0 := by intro r; rw [r,zero_mul] at ei; omega
  rw [ei,ej,show i = 1 by omega,show j = 2 by omega]
  omega

end NormalAP
