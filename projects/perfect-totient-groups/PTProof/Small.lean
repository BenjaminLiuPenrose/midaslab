module

public import PTProof.Wreath
public import PTProof.SmallValues

@[expose] public section

noncomputable section
namespace PT

/-- The regular wreath product C₃ wr C₃ times C₉ and C₁₁. -/
abbrev SmallExample := SmallCore × Multiplicative (ZMod 11)

theorem small_data : Nat.card SmallExample = 8019 ∧
    Monoid.exponent SmallExample = 99 ∧ phiG SmallExample = 5940 := by
  have hc : (Monoid.exponent SmallCore).Coprime
      (Monoid.exponent (Multiplicative (ZMod 11))) := by
    rw [core_exp,exponent_cyc]
    decide
  unfold SmallExample
  rw [Nat.card_prod, core_card, card_cyc, exponent_prod _ _ hc, core_exp,
    exponent_cyc, phiG_prod _ _ hc, core_phi, phiG_cyc,
    Nat.totient_prime (by decide : Nat.Prime 11)]
  decide

theorem small_noncomm : ¬ IsMulCommutative SmallExample := by
  intro h
  apply core_noncomm
  apply isMulCommutative_iff.mpr
  intro x y
  exact congrArg Prod.fst (isMulCommutative_iff.mp h (x,1) (y,1))

theorem small_example : Nat.card SmallExample = 8019 ∧ ¬ IsMulCommutative SmallExample ∧
    PTGroup SmallExample ∧ ¬ PTNumber (Nat.card SmallExample) := by
  refine ⟨small_data.1,small_noncomm,?_,?_⟩
  · rw [PTGroup,small_data.1,small_data.2.2]
    exact small_group_total
  · rw [small_data.1]
    intro h
    exact (by decide : 6811 ≠ 8019) (total_unique small_number_total h)

end PT
