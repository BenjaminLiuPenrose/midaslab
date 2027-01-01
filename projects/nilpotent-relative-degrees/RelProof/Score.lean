module

public import Mathlib

@[expose] public section

namespace Rel

open scoped Pointwise Classical
open Finset

variable {G : Type} [Group G]

/-- The relative subgroup commutativity degree, with both lattices represented in G. -/
noncomputable def sd (H : Subgroup G) : ℚ :=
  (Nat.card {r : Subgroup G × Subgroup G // r.1 ≤ H ∧
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)} : ℚ) /
  ((Nat.card (Subgroup H) : ℚ) * Nat.card (Subgroup G))

/-- The number of partners in the ambient group with which X fails to permute. -/
noncomputable def bad (X : Subgroup G) : ℕ :=
  Nat.card {Y : Subgroup G // (X : Set G) * (Y : Set G) ≠ (Y : Set G) * (X : Set G)}

theorem bad_normal (X : Subgroup G) [X.Normal] : bad X = 0 := by
  unfold bad
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun h => h.2 (Subgroup.set_mul_normal_comm (h.1 : Set G) X).symm⟩

theorem bad_conj (g : G) (X : Subgroup G) :
    bad (X.map (MulAut.conj g).toMonoidHom) = bad X := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAut.conj g).mapSubgroup.toEquiv fun Y => ?_
  change _ ↔ (X.map (MulAut.conj g).toMonoidHom : Set G) *
    (Y.map (MulAut.conj g).toMonoidHom : Set G) ≠
    (Y.map (MulAut.conj g).toMonoidHom : Set G) * (X.map (MulAut.conj g).toMonoidHom : Set G)
  rw [Subgroup.coe_map, Subgroup.coe_map, ← Set.image_mul, ← Set.image_mul]
  exact not_congr (Set.image_injective.mpr (MulAut.conj g).injective).eq_iff.symm

variable [Fintype (Subgroup G)]

/-- Subgroups lying below H, expressed in the ambient lattice. -/
noncomputable def below (H : Subgroup G) := univ.filter (fun X : Subgroup G => X ≤ H)

@[simp] theorem mem_below {H X : Subgroup G} : X ∈ below H ↔ X ≤ H := by simp [below]

theorem card_below (H : Subgroup G) : (below H).card = Nat.card (Subgroup H) := by
  let e : Subgroup H ≃ {X : Subgroup G // X ≤ H} :=
    { toFun := fun X => ⟨X.map H.subtype, (Subgroup.map_subtype_le X)⟩
      invFun := fun X => X.val.subgroupOf H
      left_inv := fun X => Subgroup.map_injective H.subtype_injective
        (Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_subtype_le X))
      right_inv := fun X => Subtype.ext (Subgroup.map_subgroupOf_eq_of_le X.property) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable [Finite G]

theorem complement (H : Subgroup G) :
    (∑ X ∈ below H, (bad X : ℚ)) =
    (1 - sd H) * ((Nat.card (Subgroup H) : ℚ) * Nat.card (Subgroup G)) := by
  let R (X Y : Subgroup G) := (X : Set G) * (Y : Set G) = (Y : Set G) * (X : Set G)
  let good (X : Subgroup G) := Nat.card {Y : Subgroup G // R X Y}
  have pair (X : Subgroup G) :
      (bad X : ℚ) + good X = Nat.card (Subgroup G) := by
    have eq : bad X + good X = Nat.card (Subgroup G) := by
      change Nat.card {Y // ¬ R X Y} + Nat.card {Y // R X Y} = _
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [add_comm,card_filter_add_card_filter_not,card_univ]
    exact_mod_cast eq
  have cnt : Nat.card {r : Subgroup G × Subgroup G // r.1 ≤ H ∧ R r.1 r.2} =
      ∑ X ∈ below H, good X := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun X Y => X ≤ H ∧ R X Y)), Nat.card_sigma, below, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : X ≤ H
    · simp only [h,true_and,ite_true,good]
    · simp [h]
  have total : (∑ X ∈ below H, (bad X : ℚ)) + (∑ X ∈ below H, (good X : ℚ)) =
      (Nat.card (Subgroup H) : ℚ) * Nat.card (Subgroup G) := by
    rw [← sum_add_distrib]
    simp only [pair, sum_const, nsmul_eq_mul, card_below]
  have den : (Nat.card (Subgroup H) : ℚ) * Nat.card (Subgroup G) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  unfold sd
  rw [sub_mul,one_mul,div_mul_cancel₀ _ den,cnt,Nat.cast_sum]
  exact eq_sub_of_add_eq total

end Rel
