module

public import Mathlib

/-!
# The smallest nonabelian group with a complete integral

A finite group H is a complete integral of G when its derived subgroup is isomorphic to G and
the subgroups of G are, up to isomorphism, exactly the derived subgroups of subgroups of H. The
least order of a nonabelian finite group with a finite complete integral is twelve. The
alternating group on four letters, with the symmetric group as integral, is the only example of
that order. There is no bound on the order of the integral. The full classification of groups
with complete integrals is outside this result.

Source of the question: Completely realizable groups, Georgiana Fasolă, Marius Tărnăuceanu,
https://doi.org/10.1142/S0219498824501639

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
open Subgroup
open scoped commutatorElement
namespace IntegralTest
variable {G : Type*} [Group G]
open Equiv

/-- The symmetric group on four letters. -/
abbrev Sym4 := Perm (Fin 4)
end IntegralTest
end

section
open Subgroup alternatingGroup
namespace IntegralTest

/-- The alternating group on four letters, as a subgroup of `Sym4`. -/
abbrev Alt4 : Subgroup Sym4 := alternatingGroup (Fin 4)
end IntegralTest
end

section
open Subgroup
namespace IntegralTest

/-- `H` is a complete integral of `G` in the sense of Fasolă and Tărnăuceanu. The derived
subgroup of `H` is isomorphic to `G`, and up to isomorphism the subgroups of `G` are exactly the
derived subgroups of subgroups of `H`. -/
def CompleteIntegral (G H : Type*) [Group G] [Group H] : Prop :=
  Nonempty (G ≃* ↥⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆) ∧
  (∀ A : Subgroup G, ∃ K : Subgroup H, Nonempty (A ≃* ↥⁅K,K⁆)) ∧
  (∀ K : Subgroup H, ∃ A : Subgroup G, Nonempty (↥⁅K,K⁆ ≃* A))

/-- The symmetric group on four letters is a complete integral of the alternating group. -/
theorem sym_complete : CompleteIntegral Alt4 Sym4 := by
  sorry

/-- A finite nonabelian group with a finite complete integral has order at least twelve. There
is no bound on the order of the integral. -/
theorem lower_bound {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (hn : ¬ IsMulCommutative G) (hc : CompleteIntegral G H) : 12 ≤ Nat.card G := by
  sorry

/-- At order twelve the alternating group is the only nonabelian example up to isomorphism. -/
theorem equality_case {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (hn : ¬ IsMulCommutative G) (hc : CompleteIntegral G H) (n : Nat.card G = 12) :
    Nonempty (G ≃* Alt4) := by
  sorry

/-- The alternating group on four letters is a smallest nonabelian finite group with a complete
integral, as conjectured by Fasolă and Tărnăuceanu. -/
theorem smallest :
    Nat.card Alt4 = 12 ∧ ¬ IsMulCommutative Alt4 ∧ Finite Sym4 ∧
    CompleteIntegral Alt4 Sym4 ∧
    ∀ (G H : Type*) [Group G] [Finite G] [Group H] [Finite H],
      ¬ IsMulCommutative G → CompleteIntegral G H → Nat.card Alt4 ≤ Nat.card G := by
  sorry
end IntegralTest
end
