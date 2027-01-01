module

public import Mathlib

@[expose] public section

namespace AC

/-- Absolute center, the subgroup fixed pointwise by every automorphism. -/
def L (G : Type) [Group G] : Subgroup G where
  carrier := {x | ∀ e : G ≃* G, e x = x}
  one_mem' := fun e => e.map_one
  mul_mem' := fun {x y} hx hy e => (map_mul e x y).trans (congrArg₂ (· * ·) (hx e) (hy e))
  inv_mem' := fun {x} hx e => (map_inv e x).trans (congrArg Inv.inv (hx e))

/-- The three clauses on page 1827 of Fasolă and Tărnăuceanu. -/
def CompletelyRealisable (A : Type) [CommGroup A] : Prop :=
  ∃ (H : Type) (_ : Group H), Finite H ∧
    Nonempty (A ≃* L H) ∧
    (∀ U : Subgroup A, ∃ K : Subgroup H, Nonempty (U ≃* L K)) ∧
    (∀ K : Subgroup H, ∃ U : Subgroup A, Nonempty (U ≃* L K))

open SemidirectProduct

/-- The full conjecture, including both directions of the subgroup condition. -/
theorem answer (A : Type) [CommGroup A] [Finite A] : CompletelyRealisable A := by
  sorry

/-- A cyclic normal factor of odd squarefree order and an abelian complement
of coprime order suffice for all three clauses. -/
theorem semidirect_answer (A : Type) [CommGroup A] [Finite A] :
    ∃ (N : Type) (_ : CommGroup N) (B : Type) (_ : CommGroup B) (φ : B →* MulAut N),
      Finite N ∧ Finite B ∧ IsCyclic N ∧ Odd (Nat.card N) ∧ Squarefree (Nat.card N) ∧
      (Nat.card N).Coprime (Nat.card B) ∧
      Nonempty (A ≃* L (N ⋊[φ] B)) ∧
      (∀ U : Subgroup A, ∃ K : Subgroup (N ⋊[φ] B), Nonempty (U ≃* L K)) ∧
      (∀ K : Subgroup (N ⋊[φ] B), ∃ U : Subgroup A, Nonempty (U ≃* L K)) := by
  sorry

end AC
