module

public import Mathlib

/-!
# Two counterexamples in subgroup lattices

A finite abelian 2-group of order 64 has type given by the nonincreasing
exponents in its cyclic decomposition, padded on the right with zeros to
length six. The lexicographic comparison starts at the largest part.

Both papers ask whether a count strictly decreases in this order. At the
prime 2, the 2013 paper counts intervals isomorphic to the subspace lattice
of a two-dimensional vector space over the field of two elements. These
are convex five-element diamonds. The 2016 paper allows every diamond
sublattice. We answer only the last question of Problem 5.2 in each paper.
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

open scoped Classical
variable {L : Type*} [Lattice L]

/-- A five-element diamond sublattice. With convexity required it is the entire interval. -/
def Five (convex : Bool) (t : Finset L) : Prop :=
  t.card = 5 ∧ ∃ (l u : L) (s : Finset L),
    t = insert l (insert u s) ∧ s.card = 3 ∧
    (∀ x ∈ s, l < x ∧ x < u) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ⊓ y = l ∧ x ⊔ y = u) ∧
    (convex = true → ∀ w, l ≤ w → w ≤ u → w ∈ t)

/-- The number of five-element diamonds of additive subgroups of G.
If convex is true we require that the five-element set be an interval. -/
noncomputable def total (G : Type) [AddCommGroup G] (convex : Bool) : ℕ :=
  Nat.card {t : Finset (AddSubgroup G) // Five convex t}

/-- Strict decrease for abelian groups of order 64, in increasing lexicographic
order of their exponent partitions. The parameter selects convex or all diamonds. -/
def DecreasesAt64 (convex : Bool) : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (a b : List ℕ), HasType 2 6 a G → HasType 2 6 b H → List.Lex (· < ·) a b →
    total H convex < total G convex

/-- The two groups have order 64, with the displayed decompositions and
the indicated strict lexicographic order. Both counts increase. -/
theorem reversal :
    HasType 2 6 [2,2,2,0,0,0] (ZMod 4 × ZMod 4 × ZMod 4) ∧
    HasType 2 6 [3,1,1,1,0,0] (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) ∧
    List.Lex (· < ·) [2,2,2,0,0,0] [3,1,1,1,0,0] ∧
    total (ZMod 4 × ZMod 4 × ZMod 4) false = 861 ∧
    total (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) false = 2177 ∧
    total (ZMod 4 × ZMod 4 × ZMod 4) true = 189 ∧
    total (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2) true = 497 := by
  sorry

/-- Fodor and Tărnăuceanu (2016), last question of Problem 5.2.
Counting all diamonds does not give strict decrease. -/
theorem all_diamonds : ¬ DecreasesAt64 false := by
  sorry

/-- Tărnăuceanu and Fodor (2013), last question of Problem 5.2.
For p = 2 their intervals are precisely the convex diamonds. -/
theorem convex_diamonds : ¬ DecreasesAt64 true := by
  sorry

end Diamonds
