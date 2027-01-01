module

public import PTProof.Product
public import PTProof.ExtraValues

@[expose] public section

/-! Counting elements of order 399 in a product with a cyclic factor. -/

noncomputable section
namespace PT

abbrev C399 := Multiplicative (ZMod 399)

def exactOrder (G : Type) [Group G] (d : ℕ) : Set G := {x | orderOf x = d}

private theorem cyc_count {d : ℕ} (hd : d ∣ 399) : (exactOrder C399 d).ncard = d.totient := by
  classical
  unfold exactOrder
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply IsCyclic.card_orderOf_eq_totient
  rw [← Nat.card_eq_fintype_card,card_cyc]
  exact hd

private theorem divisor_cases {d p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : d ∣ p*m) (h : p.lcm d = p*m) : d = p*m ∨ d = m := by
  have hx : m ∣ d := Nat.dvd_of_mul_dvd_mul_left hp.pos (h ▸ Nat.lcm_dvd_mul p d)
  obtain ⟨b,rfl⟩ := hx
  rw [mul_comm p] at hd
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left hm hd) with hb | hb
  · right; rw [hb,mul_one]
  · left; rw [hb,mul_comm]

private theorem lcm_cases {r d : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 19) (hd : d ∣ 399) :
    r.lcm d = 399 ↔ d = 399 ∨ (r = 3 ∧ d = 133) ∨ (r = 19 ∧ d = 21) := by
  constructor
  · intro h
    rcases hr with rfl | rfl | rfl
    · exact Or.inl (by simpa using h)
    · rcases divisor_cases Nat.prime_three (by decide : 0 < 133) hd h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl ⟨rfl,h'⟩)
    · rcases divisor_cases (by decide : Nat.Prime 19) (by decide : 0 < 21) hd h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨rfl,h'⟩)
  · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rcases hr with rfl|rfl|rfl <;> decide
    · decide
    · decide

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exponent_399 (ho : ∀ x : G, orderOf x = 1 ∨ orderOf x = 3 ∨ orderOf x = 19) :
    Monoid.exponent (G × C399) = 399 := by
  rw [Monoid.exponent_prod,exponent_cyc,lcm_eq_nat_lcm]
  apply Nat.dvd_antisymm _ (Nat.dvd_lcm_right _ _)
  refine Nat.lcm_dvd (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr ?_) (dvd_refl _)
  intro x
  apply orderOf_dvd_iff_pow_eq_one.mp
  rcases ho x with h|h|h <;> rw [h] <;> decide

/-- The cyclic coordinate has order 399, 133 or 21. In the last two
cases the other coordinate supplies the missing prime factor. -/
theorem phi_399 (ho : ∀ x : G, orderOf x = 1 ∨ orderOf x = 3 ∨ orderOf x = 19) :
    phiG (G × C399) = Nat.card G * 216 +
      (Nat.card {x : G // orderOf x = 3} * 108 + Nat.card {x : G // orderOf x = 19} * 12) := by
  let A := (Set.univ : Set G) ×ˢ exactOrder C399 399
  let B := exactOrder G 3 ×ˢ exactOrder C399 133
  let C := exactOrder G 19 ×ˢ exactOrder C399 21
  have he : exactOrder (G × C399) 399 = A ∪ (B ∪ C) := by
    ext z
    have hd := orderOf_dvd_natCard z.2
    rw [card_cyc] at hd
    simp only [A,B,C,exactOrder,Set.mem_union,Set.mem_prod,Set.mem_univ,Set.mem_ofPred_eq,
      true_and,Prod.orderOf]
    exact lcm_cases (ho z.1) hd
  have hA : Disjoint A (B ∪ C) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz h
    have ha : orderOf z.2 = 399 := hz.2
    rcases h with hb|hc
    · have : orderOf z.2 = 133 := hb.2
      omega
    · have : orderOf z.2 = 21 := hc.2
      omega
  have hB : Disjoint B C := by
    refine Set.disjoint_left.mpr ?_
    intro z hb hc
    have : orderOf z.2 = 133 := hb.2
    have : orderOf z.2 = 21 := hc.2
    omega
  change Nat.card (exactOrder (G × C399) (Monoid.exponent (G × C399))) = _
  rw [exponent_399 ho,Nat.card_coe_set_eq,he,Set.ncard_union_eq hA,Set.ncard_union_eq hB]
  unfold A B C
  rw [Set.ncard_prod,Set.ncard_prod,Set.ncard_prod,Set.ncard_univ,
    cyc_count (dvd_refl 399),cyc_count (by decide : 133 ∣ 399),
    cyc_count (by decide : 21 ∣ 399),tot_399,tot_133,tot_21,
    ← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  rfl

end PT
