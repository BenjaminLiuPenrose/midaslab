module

public import PTProof.Count
public import PTProof.Frobenius

@[expose] public section

/-! A nonabelian perfect totient group of order 22743. -/

namespace PT

/-- The affine group of order 57 times the cyclic group of order 399. -/
abbrev AffineExample := Frob × C399

theorem affine_card : Nat.card AffineExample = 22743 := by
  rw [AffineExample,Nat.card_prod,frob_card,card_cyc]

theorem affine_phi : phiG AffineExample = 16632 := by
  have h := phi_399 frob_orders
  rw [frob_card,frob_three,frob_nineteen] at h
  exact h

theorem affine_noncomm : ¬ IsMulCommutative AffineExample := by
  intro h
  apply frob_noncomm
  apply isMulCommutative_iff.mpr
  intro x y
  exact congrArg Prod.fst (isMulCommutative_iff.mp h (x,1) (y,1))

theorem affine_example : Nat.card AffineExample = 22743 ∧ ¬ IsMulCommutative AffineExample ∧
    PTGroup AffineExample ∧ ¬ PTNumber (Nat.card AffineExample) := by
  refine ⟨affine_card,affine_noncomm,?_,?_⟩
  · rw [PTGroup,affine_card,affine_phi]
    exact nonab_total
  · rw [affine_card]
    intro h
    exact (by decide : 18151 ≠ 22743) (total_unique nonab_number h)

end PT
