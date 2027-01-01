module

public import FactorProof.Main

/-!
# Tărnăuceanu's Conjecture 6

All finite groups of order p^n are covered, including noncommutative groups.
Order matters in the pair (H,K). We require the set product HK to be G.
No disjointness, properness, or normality is imposed.
-/

@[expose] public section

namespace Factorizations

abbrev Pairs (G : Type) [Group G] :=
  {r : Subgroup G × Subgroup G // ∀ x : G, ∃ h ∈ r.1, ∃ k ∈ r.2, h * k = x}

noncomputable def count (G : Type) [Group G] : ℕ := Nat.card (Pairs G)

abbrev Model (p n : ℕ) := Fin n → Multiplicative (ZMod p)

variable {p n : ℕ} [Fact p.Prime] (G : Type) [Group G] [Finite G]

/-- Conjecture 6, Ars Combinatoria 128 (2016), p. 6. -/
theorem maximum (h : Nat.card G = p ^ n) : count G ≤ count (Model p n) :=
  Factor.conjecture_six G h

/-- The maximum determines the group up to isomorphism. -/
theorem equality (h : Nat.card G = p ^ n) :
    count G = count (Model p n) ↔ Nonempty (G ≃* Model p n) :=
  Factor.equality_iff G h

/-- Simultaneous domination for every ordered pair of factor sizes. -/
theorem embedding (h : Nat.card G = p ^ n) :
    ∃ i : Pairs G ↪ Pairs (Model p n), ∀ r,
      Nat.card r.val.1 = Nat.card (i r).val.1 ∧
      Nat.card r.val.2 = Nat.card (i r).val.2 :=
  Factor.size_preserving G h

end Factorizations
