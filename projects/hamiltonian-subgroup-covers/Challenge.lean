module

public import Mathlib

/-!
# Counting covers of finite Hamiltonian groups by proper subgroups

For a finite group in which every subgroup is normal, in particular for every finite Hamiltonian
group, exact formulas give the number of sets of r distinct proper subgroups whose union is the
group. One formula uses a finite table depending only on r, together with epimorphism counts and
the total number of proper subgroups. Another reduces the exponents of the cyclic factors to
bounds depending on r. The table multiplicities are computed from the cyclic factors. This gives
a counting formula for a problem of Tărnăuceanu (2013).

Source of the question: Some combinatorial aspects of finite Hamiltonian groups, Marius Tărnăuceanu,
https://bims.iranjournals.ir/article_446.html

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]

/-- The union of the subgroups in `s` is the whole group. -/
def Covers (s : Finset (Subgroup G)) : Prop := ∀ x : G, ∃ H ∈ s, x ∈ H
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]

/-- The finite set of all subgroups of `G`. -/
def allSubs (G : Type*) [Group G] [Finite G] : Finset (Subgroup G) :=
  (Set.univ : Set (Subgroup G)).toFinite.toFinset

/-- The subgroups allowed in a cover: all proper subgroups, with the trivial subgroup also
excluded when `b` is false. -/
def pool (G : Type*) [Group G] [Finite G] (b : Prop) :=
  (allSubs G).filter fun H => H ≠ ⊤ ∧ (b ∨ H ≠ ⊥)

/-- The families of exactly `r` distinct members of `U` whose union is the group. -/
def covers (U : Finset (Subgroup G)) (r : ℕ) :=
  (powersetCard r U).filter Covers

/-- The members of `s` of index at most `r!`. -/
def low (r : ℕ) (s : Finset (Subgroup G)) := s.filter fun H => H.index ≤ r.factorial
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
variable {Q : Type*} [Group Q] [Finite Q]

/-- The intersection of all members of a family. The empty family gives the whole group. -/
def joint (s : Finset (Subgroup G)) : Subgroup G := ⨅ H : s, H.val
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
variable {Q : Type*} [Group Q] [Finite Q]

/-- The number of covering families of `j` allowed subgroups of index at most `r!` with trivial
intersection. -/
def exactCount (Q : Type*) [Group Q] [Finite Q] (b : Prop) (r j : ℕ) :=
  ((covers (low r (pool Q b)) j).filter fun s => joint s = ⊥).card
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
variable {Q : Type*} [Group Q] [Finite Q]

/-- The surjective homomorphisms from `G` to `Q`. -/
abbrev epimorphisms (G Q : Type*) [Group G] [Group Q] :=
  {f : G →* Q // Function.Surjective f}

/-- The number of epimorphisms to `Q` divided by the number of automorphisms of `Q`. For finite
groups this counts the normal subgroups of `G` with quotient isomorphic to `Q`. -/
def mult (G Q : Type*) [Group G] [Group Q] :=
  Nat.card (epimorphisms G Q) / Nat.card (Q ≃* Q)
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
variable {ι : Type*} [Fintype ι] (Q : ι → Type*) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]

/-- The sum of `w` over the table entries of order at most `m`, weighted by the number of
kernels in `G`. -/
def tableSum (G : Type*) [Group G] (m : ℕ) (w : ι → ℕ) :=
  ∑ i, if Nat.card (Q i) ≤ m then mult G (Q i) * w i else 0

/-- Whether the trivial subgroup of the quotient pulls back to an allowed subgroup of `G`. -/
def allow (G : Type*) (b : Prop) (i : ι) := b ∨ Nat.card (Q i) ≠ Nat.card G

/-- The bound `(r!)^(r+1)` on the orders of the groups in the table. -/
def bound (r : ℕ) := r.factorial^r.succ

/-- The table formula. `M` counts allowed subgroups of index at most `r!`. The terms count
covering families by their `j` members of small index, and the remaining `r-j` members are
chosen freely. -/
def evaluation (G : Type*) [Group G] (L : ℕ) (b : Prop) (r : ℕ) :=
  let M := tableSum Q G r.factorial (fun i =>
    if Nat.card (Q i) ≠ 1 ∧ allow Q G b i then 1 else 0)
  ∑ j ∈ range (r+1), tableSum Q G (r.factorial^j)
      (fun i => exactCount (Q i) (allow Q G b i) r j) * (L-M).choose (r-j)
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]

/-- Group structures on the sets `Fin k` with `k ≤ n`. -/
abbrev Label (n : ℕ) := Σ k : Fin (n+1), Group (Fin k.val)

/-- There are finitely many such group structures, since the multiplication determines the
group. -/
instance finiteLabel (n : ℕ) : Finite (Label n) := by
  have (k : Fin (n+1)) : Finite (Group (Fin k.val)) :=
    Finite.of_injective (fun g : Group (Fin k.val) => g.mul) fun _ _ h => Group.ext h
  unfold Label
  infer_instance

/-- The underlying set of a labelled group. -/
def model {n : ℕ} (i : Label n) := Fin i.1.val

/-- The group structure of a label. -/
instance modelGroup {n : ℕ} (i : Label n) : Group (model i) := i.2

/-- Each labelled group is finite. -/
instance modelFinite {n : ℕ} (i : Label n) : Finite (model i) := by unfold model; infer_instance

/-- Isomorphism of labelled groups. -/
def iso (n : ℕ) : Setoid (Label n) where
  r i j := Nonempty (model i ≃* model j)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨g⟩ => ⟨e.trans g⟩⟩

/-- The isomorphism classes of groups of order at most `n`. -/
abbrev Idx (n : ℕ) := Quotient (iso n)

/-- There are finitely many isomorphism classes. -/
instance idxFintype (n : ℕ) : Fintype (Idx n) := Fintype.ofFinite _

/-- A chosen representative of an isomorphism class. -/
abbrev rep {n : ℕ} (i : Idx n) := model i.out
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
variable {C Q : Type*} [Group C] [Group Q] {c : C}
omit [Finite G]
section
variable (hc : Subgroup.zpowers c = ⊤)
include hc

/-- The image `x` of a new cyclic generator of order `d` is permitted and enlarges the previous
image `R` to `S`. -/
def Accept (d : ℕ) (R S : Subgroup Q) (x : Q) :=
  x^d = 1 ∧ (∀ a ∈ R, Commute a x) ∧ R ⊔ Subgroup.zpowers x = S
end
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
variable {C Q : Type*} [Group C] [Group Q] [Finite C] [Finite Q]

/-- The finite set of homomorphisms from `G` to `Q`. -/
def homs (G Q : Type*) [Group G] [Group Q] [Finite G] [Finite Q] :
    Finset (G →* Q) := by
  let : Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (⇑f : G → Q))
    (fun _ _ h => DFunLike.coe_injective h)
  exact (Set.univ : Set (G →* Q)).toFinite.toFinset

/-- The number of homomorphisms from `G` to `Q` with image `S`. -/
def profile (G Q : Type*) [Group G] [Group Q] [Finite G] [Finite Q] (S : Subgroup Q) :=
  ((homs G Q).filter fun f => f.range = S).card

/-- The pairs of a previous image and a new generator image that give the image `S`. -/
def entries (d : ℕ) (S : Subgroup Q) :=
  ((allSubs Q) ×ˢ ((Set.univ : Set Q).toFinite.toFinset)).filter fun p =>
    Accept d p.1 S p.2

/-- The update of the image counts on adjoining a cyclic direct factor of order `d`. -/
def step (d : ℕ) (v : Subgroup Q → ℕ) (S : Subgroup Q) :=
  ∑ p ∈ entries d S, v p.1
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
universe u

/-- `G` is obtained from `K` by successively adjoining cyclic direct factors of the listed
orders. The last factor comes first in the list. -/
inductive Factors (K : Type u) [Group K] [Finite K] : (G : Type u) → [Group G] → [Finite G] → List ℕ → Prop
  | base : Factors K K []
  | add {H C G : Type u} [Group H] [Group C] [Group G] [Finite G] [Finite H] [Finite C]
      [IsCyclic C] {ds : List ℕ} :
      Factors K H ds → (G ≃* H × C) → Factors K G (Nat.card C :: ds)
variable {K H : Type u} [Group K] [Finite K] [Group H] [Finite H]
    {Q : Type*} [Group Q] [Finite Q] {ds : List ℕ}

/-- The counts of homomorphisms by image, computed from the base group and the list of cyclic
orders. -/
def vector (K : Type*) [Group K] [Finite K] (ds : List ℕ) (Q : Type*) [Group Q] [Finite Q] :=
  ds.foldr (fun d v => step d v) (profile K Q)

/-- The table sum with kernel multiplicities computed from the cyclic factors. -/
def aggregate {n : ℕ} (K : Type*) [Group K] [Finite K] (ds : List ℕ)
    (m : ℕ) (w : Idx n → ℕ) :=
  ∑ i : Idx n, if Nat.card (rep i) ≤ m then
    (vector K ds (rep i) ⊤ / Nat.card (rep i ≃* rep i)) * w i else 0

/-- The same permission as `allow`, expressed using group orders. -/
def permitted (n ord : ℕ) (b : Prop) := b ∨ n ≠ ord

/-- The table formula computed from a base group, the orders of the cyclic factors, the group
order and the number `L` of allowed subgroups. -/
def compute (K : Type*) [Group K] [Finite K] (ds : List ℕ) (order L : ℕ) (b : Prop) (r : ℕ) :=
  let ok := fun i : Idx (bound r) => permitted (Nat.card (rep i)) order b
  let M := aggregate (n := bound r) K ds r.factorial (fun i =>
    if Nat.card (rep i) ≠ 1 ∧ ok i then 1 else 0)
  ∑ j ∈ range (r+1), aggregate (n := bound r) K ds (r.factorial^j)
      (fun i => exactCount (rep i) (ok i) r j) * (L-M).choose (r-j)
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]

/-- The subgroup generated by `z^(p^e)` for all primes `p` and elements `z` of `p`-power order,
where `e` is the integer part of `(r-2)/(p-1)`. -/
def forced (G : Type*) [Group G] (r : ℕ) := Subgroup.closure
  {y : G | ∃ (z : G) (p D : ℕ), p.Prime ∧ z^(p^D) = 1 ∧ y = z^(p^((r-2)/(p-1)))}
end
end SubCovers
end

section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]
universe u

/-- The number of sets of exactly `r` distinct proper subgroups whose union is `G`. Redundant
members are allowed. -/
def answer (G : Type*) [Group G] [Finite G] (r : ℕ) :=
  Nat.card {s : Finset (Subgroup G) // s.card = r ∧ (∀ U ∈ s, U ≠ ⊤) ∧
    ∀ x : G, ∃ U ∈ s, x ∈ U}

/-- Tărnăuceanu (2013), Problem 1. For every finite group with all subgroups normal, in
particular every finite Hamiltonian group, the number of covers by `r` proper subgroups is given
by the finite table for `r` and the number of proper subgroups. -/
theorem original (hn : ∀ U : Subgroup G, U.Normal) (r : ℕ) :
    answer G r = evaluation (@rep (bound r)) G (pool G True).card True r := by
  sorry

/-- The count computed on a quotient `Q` from a decomposition of `Q` into a base group and
cyclic factors. The kernel must lie in `forced G r`. -/
theorem compressed {K Q : Type u} [Group K] [Group Q] [Finite K] [Finite Q]
    (hn : ∀ U : Subgroup G, U.Normal) (hq : ∀ U : Subgroup Q, U.Normal)
    (f : G →* Q) (hf : Function.Surjective f) (r : ℕ) (hk : f.ker ≤ forced G r)
    {ds : List ℕ} (h : Factors K Q ds) :
    answer G r = ∑ j ∈ range (r+1),
      compute K ds (Nat.card Q) (pool Q True).card True j *
      ((pool G True).card - (pool Q True).card).choose (r-j) := by
  sorry

/-- The count reduces to the quotient by `forced G r`, whose cyclic factors have exponents
bounded in terms of `r`. -/
theorem power_formula (hn : ∀ U : Subgroup G, U.Normal) (r : ℕ) :
    answer G r = ∑ j ∈ range (r+1), answer (G ⧸ forced G r) j *
      ((pool G True).card - (pool (G ⧸ forced G r) True).card).choose (r-j) := by
  sorry
end
end SubCovers
end
