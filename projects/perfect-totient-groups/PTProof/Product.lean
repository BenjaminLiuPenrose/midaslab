module

public import PTProof.Base

@[expose] public section

/-! Totients of groups of prime exponent, cyclic groups, and products
    of groups whose exponents are relatively prime. -/

noncomputable section
namespace PT

theorem exponent_prod (G H : Type) [Group G] [Group H]
    (hc : Nat.Coprime (Monoid.exponent G) (Monoid.exponent H)) :
    Monoid.exponent (G × H) = Monoid.exponent G * Monoid.exponent H := by
  rw [Monoid.exponent_prod, lcm_eq_nat_lcm, hc.lcm_eq_mul]

private theorem lcm_full {a b m n : ℕ} (ha : a ∣ m) (hb : b ∣ n) (hc : m.Coprime n) :
    a.lcm b = m.lcm n ↔ a = m ∧ b = n := by
  constructor
  · intro h
    have hd : m.lcm n ∣ a*b := h ▸ Nat.lcm_dvd_mul a b
    exact ⟨Nat.dvd_antisymm ha ((hc.of_dvd_right hb).dvd_of_dvd_mul_right
             ((Nat.dvd_lcm_left _ _).trans hd)),
      Nat.dvd_antisymm hb ((hc.symm.of_dvd_right ha).dvd_of_dvd_mul_left
             ((Nat.dvd_lcm_right _ _).trans hd))⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem phiG_prod (G H : Type) [Group G] [Group H]
    (hc : Nat.Coprime (Monoid.exponent G) (Monoid.exponent H)) :
    phiG (G × H) = phiG G * phiG H := by
  have he (z : G × H) : orderOf z = Monoid.exponent (G × H) ↔
      orderOf z.1 = Monoid.exponent G ∧ orderOf z.2 = Monoid.exponent H := by
    rw [Prod.orderOf, Monoid.exponent_prod, lcm_eq_nat_lcm]
    exact lcm_full (Monoid.order_dvd_exponent _) (Monoid.order_dvd_exponent _) hc
  unfold phiG
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun := fun z => (⟨z.val.1, ((he z.val).mp z.property).1⟩,
                       ⟨z.val.2, ((he z.val).mp z.property).2⟩)
    invFun := fun w => ⟨(w.1.val,w.2.val),(he _).mpr ⟨w.1.property,w.2.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem phiG_cyclic (G : Type) [Group G] [Finite G] [IsCyclic G] :
    phiG G = (Nat.card G).totient := by
  classical
  let := Fintype.ofFinite G
  unfold phiG
  rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient (by rw [Nat.card_eq_fintype_card])]

theorem card_elem (p d : ℕ) [Fact p.Prime] :
    Nat.card (Multiplicative (Fin d → ZMod p)) = p ^ d := by
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem card_cyc (n : ℕ) [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n :=
  Nat.card_zmod n

theorem exponent_cyc (n : ℕ) [NeZero n] :
    Monoid.exponent (Multiplicative (ZMod n)) = n := by
  rw [IsCyclic.exponent_eq_card]
  exact Nat.card_zmod n

theorem phiG_cyc (n : ℕ) [NeZero n] :
    phiG (Multiplicative (ZMod n)) = n.totient := by
  rw [phiG_cyclic]
  exact congrArg Nat.totient (Nat.card_zmod n)

theorem phiG_cyc_prime_pow (p d : ℕ) [Fact p.Prime] [NeZero d] :
    phiG (Multiplicative (ZMod (p ^ d))) = p ^ (d - 1) * (p - 1) := by
  rw [phiG_cyc, Nat.totient_prime_pow Fact.out (Nat.pos_of_ne_zero (NeZero.ne d))]

theorem phiG_of_prime_exponent {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (h : Monoid.exponent G = p) : phiG G = Nat.card G - 1 := by
  have he : {x : G | orderOf x = Monoid.exponent G} = Set.univ \ {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and, h]
    have hd := Monoid.order_dvd_exponent x
    rw [h] at hd
    exact ⟨fun he hx => hp.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr hx)),
      fun hx => ((Nat.dvd_prime hp).mp hd).resolve_left (mt orderOf_eq_one_iff.mp hx)⟩
  change Nat.card {x : G | orderOf x = Monoid.exponent G} = _
  rw [he, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]

theorem exponent_elem (p d : ℕ) [Fact p.Prime] [NeZero d] :
    Monoid.exponent (Multiplicative (Fin d → ZMod p)) = p := by
  have hp : p.Prime := Fact.out
  have hd : Monoid.exponent (Multiplicative (Fin d → ZMod p)) ∣ p := by
    apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
    intro x
    apply Multiplicative.toAdd.injective
    ext i
    simp [nsmul_eq_mul]
  apply ((Nat.dvd_prime hp).mp hd).resolve_left
  intro h
  have := Monoid.exp_eq_one_iff.mp h
  exact false_of_nontrivial_of_subsingleton (Multiplicative (Fin d → ZMod p))

theorem phiG_elem (p d : ℕ) [Fact p.Prime] [NeZero d] :
    phiG (Multiplicative (Fin d → ZMod p)) = p ^ d - 1 := by
  rw [phiG_of_prime_exponent (Fact.out : p.Prime) (exponent_elem p d)]
  rw [card_elem]

end PT
