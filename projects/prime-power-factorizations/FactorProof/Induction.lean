module

public import FactorProof.Core

@[expose] public section

noncomputable section
namespace Factor

theorem order_Cp (p : ℕ) : Nat.card (Cp p) = p :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

theorem order_model (p n : ℕ) : Nat.card (Fin n → Cp p) = p ^ n := by
  rw [Nat.card_fun, Nat.card_fin, order_Cp]

theorem pow_model (p n : ℕ) (x : Fin n → Cp p) : x ^ p = 1 := by
  funext i
  rw [Pi.pow_apply, Pi.one_apply]
  simpa only [order_Cp] using (pow_card_eq_one' (x := x i))

def cons_model (p n : ℕ) : ((Fin n → Cp p) × Cp p) ≃* (Fin (n+1) → Cp p) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Cp p))
  map_mul' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [Fin.consEquiv_apply]

theorem central_piece (p : ℕ) [Fact p.Prime]
    {n : ℕ} (G : Type) [Group G] [Finite G] (h : Nat.card G = p ^ (n + 1)) :
    ∃ Z : Subgroup G, Nat.card Z = p ∧ Z ≤ Subgroup.center G := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card h
  have hn : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (h.symm ▸ Nat.one_lt_pow (Nat.succ_ne_zero n) hp.one_lt)
  obtain ⟨k, hk, hZ⟩ :=
    (hG.to_subgroup (Subgroup.center G)).nontrivial_iff_card.mp hG.center_nontrivial
  obtain ⟨Z, h₁, h₂⟩ := Sylow.exists_subgroup_card_pow_prime_le hp (n := 1) (Subgroup.center G)
    (by rw [hZ]; exact pow_dvd_pow p hk)
  exact ⟨Z, by simpa using h₁, h₂⟩

theorem order_quot {p n : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (h : Nat.card G = p ^ (n + 1)) {Z : Subgroup G} (hZ : Nat.card Z = p) :
    Nat.card (G ⧸ Z) = p ^ n := by
  apply Nat.mul_right_cancel (Fact.out : p.Prime).pos
  rw [← pow_succ, ← h, Z.card_eq_card_quotient_mul_card_subgroup, hZ]

/-- Peeling off central subgroups of order p reduces the comparison to a single lift. -/
theorem by_order (p : ℕ) [Fact p.Prime] (step :
    ∀ {G Q E : Type} [Group G] [Group Q] [CommGroup E] [Finite G] [Finite Q] [Finite E]
      (q : G →* Q), Function.Surjective q → Nat.card q.ker = p → q.ker ≤ Subgroup.center G →
      IsPGroup p Q → (∀ x : E, x ^ p = 1) → Nat.card Q = Nat.card E → Dom Q E → Dom G (E × Cp p))
    {n : ℕ} (G : Type) [Group G] [Finite G] (h : Nat.card G = p ^ n) :
    Dom G (Fin n → Cp p) := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using h)).1
    let := uniqueOfSubsingleton (1 : G)
    exact dom_equiv MulEquiv.ofUnique
  | succ n ih =>
    obtain ⟨Z, hZ, hc⟩ := central_piece p G h
    have : Z.Normal := Subgroup.normal_of_le_center hc
    have hQ := order_quot h hZ
    have hD := step (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)
      (by rwa [QuotientGroup.ker_mk']) (by rwa [QuotientGroup.ker_mk'])
      (IsPGroup.of_card hQ) (pow_model p n) (hQ.trans (order_model p n).symm) (ih _ hQ)
    exact hD.trans (dom_equiv (cons_model p n))

end Factor
