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

theorem mem_L {G : Type} [Group G] {x : G} : x ∈ L G ↔ ∀ e : G ≃* G, e x = x := Iff.rfl

theorem central {G : Type} [Group G] {x : G} (hx : x ∈ L G) : x ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  have h := (mem_L.mp hx) (MulAut.conj g)
  rw [MulAut.conj_apply] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- The three clauses on page 1827 of Fasolă and Tărnăuceanu. -/
def CompletelyRealisable (A : Type) [CommGroup A] : Prop :=
  ∃ (H : Type) (_ : Group H), Finite H ∧
    Nonempty (A ≃* L H) ∧
    (∀ U : Subgroup A, ∃ K : Subgroup H, Nonempty (U ≃* L K)) ∧
    (∀ K : Subgroup H, ∃ U : Subgroup A, Nonempty (U ≃* L K))

end AC
