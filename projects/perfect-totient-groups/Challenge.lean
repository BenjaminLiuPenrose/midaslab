module

public import Mathlib

/-!
# Perfect totient groups whose orders fail the integer condition

Tărnăuceanu's question after Proposition 6 of *Perfect totient groups*
(2025, p. 68) asks whether such a noncyclic finite group exists.
The sum has a different first term for a group and for its order.
The two additional statements specify attainable orders and group classes.
They assert no lower bounds.
-/

@[expose] public section

noncomputable section
namespace PT

/-- The group totient counts elements whose order is the group exponent. -/
def phiG (G : Type) [Group G] : ℕ := Nat.card {x : G // orderOf x = Monoid.exponent G}

/-- Sum Euler's totient trajectory starting at x and ending at the first 1,
including both endpoints. The paper numbers x as term one. -/
def Total (x s : ℕ) : Prop :=
  ∃ k : ℕ, Nat.totient^[k] x = 1 ∧
    (∀ j < k, Nat.totient^[j] x ≠ 1) ∧
    ∑ j ∈ Finset.range (k+1), Nat.totient^[j] x = s

/-- The sum starting at the group totient equals the group order. -/
def PTGroup (G : Type) [Group G] : Prop := Total (phiG G) (Nat.card G)

/-- The sum starting at the ordinary Euler totient of n equals n. -/
def PTNumber (n : ℕ) : Prop := Total n.totient n

/-- Affirmative answer to the original existence question. -/
theorem answer : ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ IsCyclic G ∧
    PTGroup G ∧ ¬ PTNumber (Nat.card G) := by
  sorry

/-- An abelian example of order 349695 exists. -/
theorem abelian_answer : ∃ (G : Type) (_ : CommGroup G), Finite G ∧
    Nat.card G = 349695 ∧ ¬ IsCyclic G ∧ PTGroup G ∧ ¬ PTNumber (Nat.card G) := by
  sorry

/-- A nonabelian nilpotent example of order 8019 exists. -/
theorem nilpotent_answer : ∃ (G : Type) (_ : Group G), Finite G ∧
    Group.IsNilpotent G ∧ Nat.card G = 8019 ∧ ¬ IsMulCommutative G ∧
    PTGroup G ∧ ¬ PTNumber (Nat.card G) := by
  sorry

end PT
