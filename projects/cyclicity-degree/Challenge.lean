module

public import Mathlib

@[expose] public section

/-! Independent comparison statements for Conjecture 4.0.5(b) and its extension. -/

noncomputable section
namespace CyclicProof

abbrev Model (p n : ℕ) := Multiplicative (Fin n → ZMod p)

def cycles (G : Type) [Group G] : Set (Subgroup G) := {H | IsCyclic H}

def degree (G : Type) [Group G] : ℚ :=
  (Nat.card (cycles G) : ℚ) / (Nat.card (Subgroup G) : ℚ)

theorem conjecture_4_0_5_b {p n : ℕ} [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : Nat.card G = p ^ n) :
    degree (Model p n) ≤ degree G ∧
    (degree (Model p n) = degree G ↔ Nonempty (G ≃* Model p n)) := by
  sorry

theorem minimum {p n : ℕ} [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (hg : Nat.card G = p ^ n) :
    degree (Model p n) ≤ degree G ∧
    (degree (Model p n) = degree G ↔ Nonempty (G ≃* Model p n)) := by
  sorry

end CyclicProof
