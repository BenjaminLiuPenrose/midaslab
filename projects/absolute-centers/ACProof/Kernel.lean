module

public import Mathlib
public import ACProof.Shear

@[expose] public section

namespace AC
open scoped IsMulCommutative

/-- An odd-order absolute central element has order whose square divides the
group order. In particular its order cannot be supported on a squarefree
factor coprime to the remaining factor. -/
theorem fixed_trivial {G : Type} [Group G] [Finite G] {a b : ℕ}
    (hc : a.Coprime b) (ha : Odd a) (hs : Squarefree a) (hg : Nat.card G ∣ a*b)
    (x : G) (hx : ∀ e : G ≃* G, e x = x) (ho : orderOf x ∣ a) : x = 1 := by
  have hz : x ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact mul_inv_eq_iff_eq_mul.mp (show g * x * g⁻¹ = x from hx (MulAut.conj g))
  obtain ⟨t, ht⟩ := fixed_dvd_general (B := ↥(Subgroup.center G)) (MonoidHom.transferCenterPow G) x hz rfl
    (Or.inl (ha.of_dvd_nat ho)) x hx
  let z : Subgroup.center G := ⟨x, hz⟩
  have hd : orderOf x ∣ Nat.card (Subgroup.center G) := by
    change orderOf z.val ∣ _
    rw [Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard _
  obtain ⟨d, hd⟩ := hd
  have hx' : orderOf x ∣ (Subgroup.center G).index * d := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, ← MonoidHom.transferCenterPow_apply, ← ht, ← Subgroup.coe_pow,
      ← pow_mul, ← hd, pow_card_eq_one']
    rfl
  have hsq : orderOf x * orderOf x ∣ Nat.card G := by
    rw [← (Subgroup.center G).index_mul_card, hd, mul_left_comm]
    exact mul_dvd_mul_left _ hx'
  have hcop : (orderOf x * orderOf x).Coprime b := by
    rw [← sq]
    exact (hc.of_dvd_left ho).pow_left _
  exact orderOf_eq_one_iff.mp <| Nat.isUnit_iff.mp <| hs _ <|
    hcop.dvd_of_dvd_mul_right (hsq.trans hg)

end AC
