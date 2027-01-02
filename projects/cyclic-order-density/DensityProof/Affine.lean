module
public import Mathlib

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

open SemidirectProduct Multiplicative
variable {K : Type} [Field K] {U : Subgroup Kˣ}

def act (U : Subgroup Kˣ) : U →* MulAut (Multiplicative K) where
  toFun u :=
    { toFun := fun x => ofAdd (u.val.val * x.toAdd)
      invFun := fun x => ofAdd ((u.val⁻¹).val * x.toAdd)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_mul' := by intro x y; simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' := by intro u v; ext x; simp [mul_assoc]

abbrev Aff (U : Subgroup Kˣ) := (Multiplicative K) ⋊[act U] U

theorem off_kernel (x : Aff U) (h : x.right ≠ 1) [Finite U] :
    orderOf x ∣ Nat.card U := by
  have hne : (1 : K) ≠ x.right.val.val := by
    intro e
    exact h (Subtype.ext (Units.ext e.symm))
  let t := x.left.toAdd / (1 - x.right.val.val)
  have hc : IsConj (inr x.right : Aff U) x := by
    apply isConj_iff.mpr
    refine ⟨inl (ofAdd t),?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change t + (1 : U).val.val * 0 = x.left.toAdd + x.right.val.val * t
      have e : (1 - x.right.val.val) * t = x.left.toAdd :=
        mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
      rw [sub_mul,one_mul] at e
      rw [mul_zero,add_zero,← sub_eq_iff_eq_add]
      exact e
    · change 1 * x.right = x.right * 1
      simp
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have hc' := hc.pow (Nat.card U)
  rw [← map_pow,pow_card_eq_one',map_one] at hc'
  exact isConj_one_right.mp hc'

theorem translation {p : ℕ} [Fact p.Prime] [CharP K p]
    (x : Aff U) (h : x.right = 1) (hx : x.left ≠ 1) : orderOf x = p := by
  have e : x = inl x.left := SemidirectProduct.ext rfl h
  rw [e,orderOf_injective _ inl_injective]
  apply orderOf_eq_prime _ hx
  apply Multiplicative.toAdd.injective
  change p • x.left.toAdd = 0
  rw [nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]

end OrderDensity
end
