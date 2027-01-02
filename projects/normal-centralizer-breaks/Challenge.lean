module

public import Mathlib

/-!
# Breaking points among centralizers of normal subgroups

A breaking point among the centralizers of normal subgroups of G is one strictly between the
center and G that is comparable with every other such centralizer. For an arbitrary group, one
exists if and only if some noncentral element passes an explicit test on directed paths in the
table recording which elements commute with all conjugates of a given element. For a finite
group, the row sizes of this table determine all breaking points through a numerical test. This
gives a recognition criterion for an open problem of Tărnăuceanu (2018).

Source of the question: Breaking points in centralizer lattices, Marius Tărnăuceanu,
https://doi.org/10.1016/j.crma.2018.06.006

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
namespace NormalBreak
open Subgroup
variable {G : Type*} [Group G] {S T : Set G} {A B : Subgroup G} {x y : G}

/-- The centralizer of the normal closure of `S`. -/
def polar (S : Set G) : Subgroup G := centralizer (normalClosure S : Set G)

/-- The elements commuting with every conjugate of `x`. -/
def row (x : G) : Subgroup G := polar {x}
end NormalBreak
end

section
namespace NormalBreak
open Subgroup Relation
variable {G : Type*} [Group G] {A : Subgroup G} {x y : G}

/-- A directed edge from `x` to `y`: some element commutes with all conjugates of `y` but not
with all conjugates of `x`. -/
def Step (x y : G) : Prop := ¬ row y ≤ row x

/-- The elements reachable from `x` along finite directed paths. -/
def basin (x : G) : Set G := {y | ReflTransGen Step x y}

/-- Every element reachable from `x` commutes with all conjugates of `x`. -/
def Good (x : G) : Prop := ∀ y ∈ basin x, y ∈ row x
end NormalBreak
end

section
namespace NormalBreak
open Subgroup Relation
variable {G : Type*} [Group G] {A : Subgroup G} {x y : G}

/-- `A` is a breaking point among centralizers of normal subgroups. It is such a centralizer,
lies strictly between the center and the group, and is comparable with every other such
centralizer. -/
def Breaking (A : Subgroup G) : Prop :=
  (∃ H : Subgroup G, H.Normal ∧ A = centralizer (H : Set G)) ∧
  center G < A ∧ A < ⊤ ∧
  ∀ H : Subgroup G, H.Normal → A ≤ centralizer (H : Set G) ∨ centralizer (H : Set G) ≤ A

/-- Tărnăuceanu (2018), final open problem, for an arbitrary group. A breaking point exists
exactly when some noncentral element passes the path test. -/
theorem classification (G : Type*) [Group G] :
    (∃ A : Subgroup G, Breaking A) ↔ ∃ x : G, x ∉ center G ∧ Good x := by
  sorry
end NormalBreak
end

section
namespace NormalBreak
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] {A B : Subgroup G} {S : Finset G} {x : G}

/-- The elements of `A` as a finite set. -/
noncomputable def pts (A : Subgroup G) : Finset G := univ.filter (· ∈ A)

/-- The number of elements commuting with every conjugate of `x`. -/
noncomputable def d (x : G) := #(pts (row x))

/-- The elements `x` with `d x` at least `k`. -/
noncomputable def high (G : Type*) [Group G] [Fintype G] (k : ℕ) : Finset G :=
  univ.filter fun x => k ≤ d x
end NormalBreak
end

section
namespace NormalBreak
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] {A : Subgroup G} {S : Finset G} {t : ℕ}

/-- The numerical test at a threshold `t`, using only the values of `d`. It requires a size
strictly between those of the center and the group, a mutual size condition and one equality of
sums. -/
def Test (G : Type*) [Group G] [Fintype G] (t : ℕ) : Prop :=
  let k := #(high G t);
  #(pts (center G)) < k ∧ k < Fintype.card G ∧ #(high G k) = t ∧
  (∑ x ∈ high G t, d x) = ∑ y : G, min k (d y)

/-- For a finite group the breaking points are exactly the sets `high G t` at thresholds passing
the numerical test. -/
theorem reconstruction (A : Subgroup G) :
    Breaking A ↔ ∃ t : ℕ, Test G t ∧ pts A = high G t := by
  sorry

/-- The values of `d` alone decide whether a finite group has a breaking point. -/
theorem numerical (G : Type*) [Group G] [Fintype G] :
    (∃ A : Subgroup G, Breaking A) ↔ ∃ t : ℕ, Test G t := by
  sorry
end NormalBreak
end
