module

public import Mathlib

/-!
# The lexicographic question following Conjecture 6

The author compares partitions using the decreasing list of exponents,
padded on the right with zeros. Both decompositions and both counts refer
to genuine finite abelian groups of order 64.
-/

@[expose] public section
namespace Diamonds

/-- An explicit decomposition, peeling off one cyclic factor at a time. -/
def Factors (p : ℕ) : List ℕ → (G : Type) → [AddCommGroup G] → Prop
  | [], G, _ => Subsingleton G
  | a :: t, G, _ => ∃ (K : Type) (_ : AddCommGroup K),
      Nonempty (G ≃+ ZMod (p ^ a) × K) ∧ Factors p t K

/-- The type used to compare abelian groups of order `p ^ n`. -/
def HasType (p n : ℕ) (a : List ℕ) (G : Type) [AddCommGroup G] : Prop :=
  a.length = n ∧ a.sum = n ∧ a.Pairwise (· ≥ ·) ∧ Nat.card G = p ^ n ∧ Factors p a G

end Diamonds

namespace LexCount
open Diamonds

noncomputable def count (G : Type) [AddCommGroup G] : ℕ :=
  Nat.card {r : AddSubgroup G × AddSubgroup G //
    ∀ x : G, ∃ h ∈ r.1, ∃ k ∈ r.2, h + k = x}

/-- The proposed equivalence, including the quantifiers over prime and order. -/
def LexRule : Prop :=
  ∀ (p n : ℕ), p.Prime → 0 < n →
    ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (a b : List ℕ),
      HasType p n a G → HasType p n b H →
        (count G ≥ count H ↔ a = b ∨ List.Lex (· < ·) a b)

theorem counts :
    count (ZMod 4 × ZMod 4 × ZMod 4) = 4387 ∧
    count (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) = 7371 := by
  sorry

theorem reversal :
    HasType 2 6 [2,2,2,0,0,0] (ZMod 4 × ZMod 4 × ZMod 4) ∧
    HasType 2 6 [3,1,1,1,0,0] (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) ∧
    List.Lex (· < ·) [2,2,2,0,0,0] [3,1,1,1,0,0] ∧
    count (ZMod 4 × ZMod 4 × ZMod 4) < count (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) := by
  sorry

/-- Negative answer to the ordering question, Ars Combinatoria 128, p. 6. -/
theorem lex_rule_false : ¬ LexRule := by
  sorry

end LexCount
