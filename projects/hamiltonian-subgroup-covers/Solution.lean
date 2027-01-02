module
public import CoverProof.Factors
public import CoverProof.Reduce

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


universe u

def answer (G : Type*) [Group G] [Finite G] (r : ℕ) :=
  Nat.card {s : Finset (Subgroup G) // s.card = r ∧ (∀ U ∈ s, U ≠ ⊤) ∧
    ∀ x : G, ∃ U ∈ s, x ∈ U}

theorem answer_eq (r : ℕ) : answer G r = number G True r := by
  let := Fintype.ofFinite (Subgroup G)
  unfold answer number
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext s
  simp [mem_covers,Finset.subset_iff,Covers,and_left_comm]

theorem original (hn : ∀ U : Subgroup G, U.Normal) (r : ℕ) :
    answer G r = evaluation (@rep (bound r)) G (pool G True).card True r :=
  (answer_eq r).trans (evaluate _ r True (catalogue hn _))

theorem compressed {K Q : Type u} [Group K] [Group Q] [Finite K] [Finite Q]
    (hn : ∀ U : Subgroup G, U.Normal) (hq : ∀ U : Subgroup Q, U.Normal)
    (f : G →* Q) (hf : Function.Surjective f) (r : ℕ) (hk : f.ker ≤ forced G r)
    {ds : List ℕ} (h : Factors K Q ds) :
    answer G r = ∑ j ∈ range (r+1),
      compute K ds (Nat.card Q) (pool Q True).card True j *
      ((pool G True).card - (pool Q True).card).choose (r-j) := by
  rw [answer_eq,reduction f hf hn r hk]
  simp only [true_or,factor_formula hq h]

theorem power_formula (hn : ∀ U : Subgroup G, U.Normal) (r : ℕ) :
    answer G r = ∑ j ∈ range (r+1), answer (G ⧸ forced G r) j *
      ((pool G True).card - (pool (G ⧸ forced G r) True).card).choose (r-j) := by
  rw [answer_eq,reduction (QuotientGroup.mk' (forced G r)) (QuotientGroup.mk'_surjective _)
    hn r (by rw [QuotientGroup.ker_mk'])]
  simp only [answer_eq,true_or]

end
end SubCovers
