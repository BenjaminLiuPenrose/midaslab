module

public import PTProof.Product
public import PTProof.Chain
public import PTProof.Values

@[expose] public section

noncomputable section
namespace PT

/-- The direct product of two copies of C_p and a cyclic factor. -/
abbrev Plane (p n : ℕ) := Multiplicative (Fin 2 → ZMod p) × Multiplicative (ZMod n)

variable {p n : ℕ} [Fact p.Prime] [NeZero n]

theorem plane_card (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Nat.card (Plane p n) = p^2 * n := by
  rw [Plane,Nat.card_prod,card_elem,card_cyc]

theorem plane_exponent (hc : p.Coprime n) : Monoid.exponent (Plane p n) = p*n := by
  unfold Plane
  rw [exponent_prod,exponent_elem,exponent_cyc]
  rwa [exponent_elem,exponent_cyc]

theorem plane_phi (hc : p.Coprime n) : phiG (Plane p n) = (p^2-1) * n.totient := by
  unfold Plane
  rw [phiG_prod,phiG_elem,phiG_cyc]
  rwa [exponent_elem,exponent_cyc]

theorem plane_noncyclic (hc : p.Coprime n) : ¬ IsCyclic (Plane p n) := by
  intro h
  have eq : Monoid.exponent (Plane p n) = Nat.card (Plane p n) := IsCyclic.exponent_eq_card
  rw [plane_card,plane_exponent hc] at eq
  have hp : p.Prime := Fact.out
  exact (Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)).ne
    (by rw [pow_one]; exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) eq)

abbrev AbelianExample := Plane 3 38855

private theorem coprime_example : Nat.Coprime 3 38855 := by decide

theorem abelian_data : Nat.card AbelianExample = 349695 ∧
    Monoid.exponent AbelianExample = 116565 ∧ phiG AbelianExample = 235008 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold AbelianExample
  rw [plane_card,plane_exponent coprime_example,plane_phi coprime_example,tot_38855]
  decide

theorem group_total : Total 235008 349695 := by
  exact total_step (by decide) tot_235008
    (total_step (by decide) tot_73728
      (total_step (by decide) tot_24576 (total_two_pow 13)))

theorem number_total : Total (Nat.totient 349695) 260223 := by
  rw [tot_349695]
  exact total_step (by decide) tot_176256
    (total_step (by decide) tot_55296
      (total_step (by decide) tot_18432
        (total_step (by decide) tot_6144 (total_two_pow 11))))

theorem abelian_example :
    ¬ IsCyclic AbelianExample ∧ PTGroup AbelianExample ∧ ¬ PTNumber (Nat.card AbelianExample) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨plane_noncyclic coprime_example,?_,?_⟩
  · rw [PTGroup, abelian_data.2.2, abelian_data.1]
    exact group_total
  · rw [abelian_data.1]
    intro h
    exact (by decide : 349695 ≠ 260223) (total_unique h number_total)

end PT
