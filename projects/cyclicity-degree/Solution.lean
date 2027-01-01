module

public import CyclicProof.Extremal

@[expose] public section

/-!
Cyclicity degree among groups of order p^n. Both the numerator and
denominator include the trivial subgroup. Equality is up to group isomorphism.
-/

noncomputable section
namespace CyclicProof

def degree (G : Type) [Group G] : ℚ :=
  (Nat.card (cycles G) : ℚ) / (Nat.card (Subgroup G) : ℚ)

/-- The minimum and its complete equality case for all groups of order p^n. -/
theorem minimum {p n : ℕ} [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (hg : Nat.card G = p ^ n) :
    degree (Model p n) ≤ degree G ∧
    (degree (Model p n) = degree G ↔ Nonempty (G ≃* Model p n)) := by
  have h₁ : 0 < (Nat.card (Subgroup (Model p n)) : ℚ) := by exact_mod_cast Nat.card_pos
  have h₂ : 0 < (Nat.card (Subgroup G) : ℚ) := by exact_mod_cast Nat.card_pos
  unfold degree
  rw [div_le_div_iff₀ h₁ h₂, div_eq_div_iff h₁.ne' h₂.ne']
  exact_mod_cast extremal hg

/-- Tărnăuceanu and Tóth, arXiv:1406.6899v1, Conjecture 4.0.5(b).
The same question is Conjecture 37(b) in Tărnăuceanu's habilitation thesis. -/
theorem conjecture_4_0_5_b {p n : ℕ} [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : Nat.card G = p ^ n) :
    degree (Model p n) ≤ degree G ∧
    (degree (Model p n) = degree G ↔ Nonempty (G ≃* Model p n)) :=
  minimum G hg

end CyclicProof
