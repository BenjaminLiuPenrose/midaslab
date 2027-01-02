module

public import Mathlib

/-!
# Characteristic subgroup lattices of direct products

Let H and K be finite groups with no common nontrivial direct factor. The lattice of
characteristic subgroups of H × K is abstractly isomorphic to the product of the two
characteristic subgroup lattices if and only if every homomorphism from either group to the
center of the other is trivial and the groups have no common nontrivial section fixed by all
automorphisms on both sides. A version for arbitrary finite factors uses automorphisms written
as block homomorphisms. This gives a criterion for the isomorphism asked about by Tărnăuceanu
(2013, Problem 4).

Source of the question: Some combinatorial aspects of finite Hamiltonian groups, Marius Tărnăuceanu,
https://bims.iranjournals.ir/article_446.html

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
open Subgroup
namespace CharProd
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- The characteristic subgroups of `G`, ordered by inclusion. For finite `G` this is the
lattice in Problem 4. -/
abbrev Ch (G : Type*) [Group G] := { X : Subgroup G // X.Characteristic }
end CharProd
end

section
open Subgroup
namespace CharProd
variable {G H K : Type*} [Group G] [Group H] [Group K]
variable [Finite H] [Finite K]

/-- Every automorphism of `H × K` acts by one automorphism on each factor. -/
def Diagonal (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ e : H × K ≃* H × K, ∃ u : H ≃* H, ∃ v : K ≃* K, ∀ a b, e (a,b) = (u a,v b)
end CharProd
end

section
open Subgroup
namespace CharProd
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- The matrix description of an automorphism of `H × K` for finite factors. The entries are
homomorphisms, the two images in each row commute elementwise, and the combined map has trivial
kernel. -/
structure Block (H K : Type*) [Group H] [Group K] where
  a : H →* H
  b : K →* H
  c : H →* K
  d : K →* K
  row₁ : ∀ x y, Commute (a x) (b y)
  row₂ : ∀ x y, Commute (c x) (d y)
  regular : ∀ x y, a x * b y = 1 → c x * d y = 1 → x = 1 ∧ y = 1

/-- Every block matrix describing an automorphism has trivial off-diagonal entries. -/
def NoMix (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ L : Block H K, (∀ y, L.b y = 1) ∧ (∀ x, L.c x = 1)
end CharProd
end

section
open Subgroup
namespace CharProd
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Goursat data: subgroups `A ≤ H` and `B ≤ K` with normal subgroups `M` of `A` and `N` of `B`
and an isomorphism of the quotients. -/
structure Glue (H K : Type*) [Group H] [Group K] where
  A : Subgroup H
  B : Subgroup K
  M : Subgroup A
  N : Subgroup B
  [left : M.Normal]
  [right : N.Normal]
  iso : A ⧸ M ≃* B ⧸ N
attribute [instance] Glue.left Glue.right
end CharProd
end

section
open Subgroup
namespace CharProd
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Every automorphism of `G` maps each coset of `M` in `A` to itself. In particular it
preserves `A`. -/
def Fixed (A : Subgroup G) (M : Subgroup A) [M.Normal] : Prop :=
  ∀ (u : G ≃* G) (a : A), ∃ b : A, b.val = u a.val ∧
    QuotientGroup.mk' M b = QuotientGroup.mk' M a

/-- No nontrivial section of `H` fixed by all automorphisms of `H` is isomorphic to a section of
`K` fixed by all automorphisms of `K`. -/
def NoCommon (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ D : Glue H K, Fixed D.A D.M → Fixed D.B D.N →
    ∀ x : D.A, QuotientGroup.mk' D.M x = 1

/-- For arbitrary finite factors, the characteristic subgroup lattice of `H × K` is abstractly
isomorphic to the product of the two lattices exactly when automorphisms have no off-diagonal
part and there is no common nontrivial fixed section. -/
theorem isomorphism [Finite H] [Finite K] :
    Nonempty (Ch (H × K) ≃o Ch H × Ch K) ↔ NoMix H K ∧ NoCommon H K := by
  sorry
end CharProd
end

section
open Subgroup
namespace CharProd
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- `A` is a direct factor of `G`: it is normal and has a normal complement. -/
def Direct (A : Subgroup G) : Prop :=
  A.Normal ∧ ∃ B : Subgroup G, B.Normal ∧ IsCompl A B

/-- `H` and `K` have no common nontrivial direct factor, up to isomorphism. -/
def DisjointFactors (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ (A : Subgroup H) (B : Subgroup K), Direct A → Direct B →
    (A ≃* B) → ∀ a ∈ A, a = (1 : H)

/-- Every homomorphism from `H` into the center of `K` is trivial. -/
def Silent (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ f : H →* K, (∀ a b, Commute (f a) b) → ∀ a, f a = 1
end CharProd
end

section
open Subgroup
namespace CharProd
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Without a common nontrivial direct factor, all automorphisms of `H × K` are diagonal exactly
when there are no nontrivial homomorphisms from either factor to the center of the other. -/
theorem factor_test [Finite H] [Finite K] (dis : DisjointFactors H K) :
    Diagonal H K ↔ Silent H K ∧ Silent K H := by
  sorry

/-- Tărnăuceanu (2013), Problem 4. If the finite groups `H` and `K` have no common nontrivial
direct factor, their product has a characteristic subgroup lattice abstractly isomorphic to the
product of the two lattices exactly when central homomorphisms in both directions are trivial
and there is no common nontrivial fixed section. -/
theorem product_lattice [Finite H] [Finite K] (dis : DisjointFactors H K) :
    Nonempty (Ch (H × K) ≃o Ch H × Ch K) ↔
      (Silent H K ∧ Silent K H) ∧ NoCommon H K := by
  sorry
end CharProd
end
