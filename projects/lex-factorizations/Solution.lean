module

public import LexProof.Order
public import LexProof.Tally
public import LexProof.Checks
public import DiamondProof.Types

/-!
# The lexicographic question following Conjecture 6

The author compares partitions using the decreasing list of exponents,
padded on the right with zeros. Both decompositions and both counts refer
to genuine finite abelian groups of order 64.
-/

@[expose] public section
namespace LexCount
open Diamonds

/-- The proposed equivalence, including the quantifiers over prime and order. -/
def LexRule : Prop :=
  ∀ (p n : ℕ), p.Prime → 0 < n →
    ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (a b : List ℕ),
      HasType p n a G → HasType p n b H →
        (count G ≥ count H ↔ a = b ∨ List.Lex (· < ·) a b)

theorem counts :
    count (ZMod 4 × ZMod 4 × ZMod 4) = 4387 ∧
    count (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) = 7371 := by
  obtain ⟨ea,ha⟩ := subgroupsA
  obtain ⟨eb,hb⟩ := subgroupsB
  obtain ⟨na,fa,ba,ca⟩ := a_check
  obtain ⟨nb,fb,bb,cb⟩ := b_check
  exact ⟨(count_card masksA fa ba ea ha).trans ((result_card masksA na).symm.trans ca),
         (count_card masksB fb bb eb hb).trans ((result_card masksB nb).symm.trans cb)⟩

theorem reversal :
    HasType 2 6 [2,2,2,0,0,0] (ZMod 4 × ZMod 4 × ZMod 4) ∧
    HasType 2 6 [3,1,1,1,0,0] (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) ∧
    List.Lex (· < ·) [2,2,2,0,0,0] [3,1,1,1,0,0] ∧
    count (ZMod 4 × ZMod 4 × ZMod 4) < count (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) :=
  ⟨typeA, typeB, ordered, by rw [counts.1,counts.2]; decide⟩

/-- Negative answer to the ordering question, Ars Combinatoria 128, p. 6. -/
theorem lex_rule_false : ¬ LexRule := by
  intro h
  have hge := (h 2 6 Nat.prime_two (by decide) groupA groupB earlier later typeA typeB).mpr
    (Or.inr ordered)
  exact (not_le_of_gt reversal.2.2.2) hge
end LexCount
