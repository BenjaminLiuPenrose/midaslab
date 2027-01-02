module
public import IntegralProof.Small
public import IntegralProof.Tie

open Subgroup
namespace IntegralTest

public theorem complete_obstruction {G H : Type*} [Group G] [Group H] [Finite H]
    (d : G ≃* ↥⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆)
    (allSub : ∀ A : Subgroup G, ∃ K : Subgroup H, Nonempty (A ≃* ↥⁅K,K⁆))
    (A : Subgroup G) (hc : IsCyclic A) (hi : A.index = 2) :
    ∀ x y : G, x * y = y * x := by
  obtain ⟨K, ⟨e⟩⟩ := allSub A
  let X : Subgroup H := ⁅K,K⁆
  let D : Subgroup H := ⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆
  have xd : X ≤ D := commutator_mono le_top le_top
  have idx : X.relIndex D = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := X))
    have m := X.relIndex_mul_card D
    rw [inf_eq_left.mpr xd] at m
    have c : Nat.card A = Nat.card X := Nat.card_congr e.toEquiv
    have g : Nat.card G = Nat.card D := Nat.card_congr d.toEquiv
    rw [mul_comm, m, ← g, ← c, ← hi, A.card_mul_index]
  intro x y
  apply d.injective
  rw [map_mul, map_mul]
  exact Subtype.ext (obstruction K (e.isCyclic.mp hc) idx _ (d x).property _ (d y).property)

/-- The three isomorphism conditions in Fasolă and Tărnăuceanu's definition. -/
@[expose] public def CompleteIntegral (G H : Type*) [Group G] [Group H] : Prop :=
  Nonempty (G ≃* ↥⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆) ∧
  (∀ A : Subgroup G, ∃ K : Subgroup H, Nonempty (A ≃* ↥⁅K,K⁆)) ∧
  (∀ K : Subgroup H, ∃ A : Subgroup G, Nonempty (↥⁅K,K⁆ ≃* A))

public theorem sym_complete : CompleteIntegral Alt4 Sym4 := by
  refine ⟨?_, alt_subgroups, ?_⟩
  · rw [sym_derived]
    exact ⟨MulEquiv.refl _⟩
  · intro K
    have le : ⁅K,K⁆ ≤ Alt4 := by
      rw [← sym_derived]
      exact commutator_mono le_top le_top
    exact ⟨_, ⟨(subgroupOfEquivOfLe le).symm⟩⟩

public theorem lower_bound {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (hn : ¬ IsMulCommutative G) (hc : CompleteIntegral G H) : 12 ≤ Nat.card G := by
  by_contra! lt
  obtain ⟨A,hcA,hi⟩ := small_nonabelian hn lt
  obtain ⟨⟨d⟩,h,_⟩ := hc
  exact hn (isMulCommutative_iff.mpr (complete_obstruction d h A hcA hi))

public theorem equality_case {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (hn : ¬ IsMulCommutative G) (hc : CompleteIntegral G H) (n : Nat.card G = 12) :
    Nonempty (G ≃* Alt4) := by
  rcases twelve n with e | ⟨A,hcA,hi⟩
  · exact e
  · obtain ⟨⟨d⟩,h,_⟩ := hc
    exact (hn (isMulCommutative_iff.mpr (complete_obstruction d h A hcA hi))).elim

public theorem smallest :
    Nat.card Alt4 = 12 ∧ ¬ IsMulCommutative Alt4 ∧ Finite Sym4 ∧
    CompleteIntegral Alt4 Sym4 ∧
    ∀ (G H : Type*) [Group G] [Finite G] [Group H] [Finite H],
      ¬ IsMulCommutative G → CompleteIntegral G H → Nat.card Alt4 ≤ Nat.card G := by
  refine ⟨alt_card, alt_nonabelian, inferInstance, sym_complete, ?_⟩
  intro G H _ _ _ _ hn hc
  rw [alt_card]
  exact lower_bound hn hc

end IntegralTest
