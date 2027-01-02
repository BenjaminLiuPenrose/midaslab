module
public import CoverProof.Catalog
public import CoverProof.Profile

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


universe u

inductive Factors (K : Type u) [Group K] [Finite K] : (G : Type u) → [Group G] → [Finite G] → List ℕ → Prop
  | base : Factors K K []
  | add {H C G : Type u} [Group H] [Group C] [Group G] [Finite G] [Finite H] [Finite C]
      [IsCyclic C] {ds : List ℕ} :
      Factors K H ds → (G ≃* H × C) → Factors K G (Nat.card C :: ds)

variable {K H : Type u} [Group K] [Finite K] [Group H] [Finite H]
    {Q : Type*} [Group Q] [Finite Q] {ds : List ℕ}

def vector (K : Type*) [Group K] [Finite K] (ds : List ℕ) (Q : Type*) [Group Q] [Finite Q] :=
  ds.foldr (fun d v => step d v) (profile K Q)

theorem vector_correct (h : Factors K H ds) :
    profile H Q = vector K ds Q := by
  induction h with
  | base => rfl
  | add h e ih =>
    rw [profile_congr e,profile_cyclic,ih]
    rfl

theorem mult_correct (h : Factors K H ds) :
    mult H Q = vector K ds Q ⊤ / Nat.card (Q ≃* Q) := by
  rw [mult,← profile_top,vector_correct h]

def aggregate {n : ℕ} (K : Type*) [Group K] [Finite K] (ds : List ℕ)
    (m : ℕ) (w : Idx n → ℕ) :=
  ∑ i : Idx n, if Nat.card (rep i) ≤ m then
    (vector K ds (rep i) ⊤ / Nat.card (rep i ≃* rep i)) * w i else 0

def permitted (n ord : ℕ) (b : Prop) := b ∨ n ≠ ord

def compute (K : Type*) [Group K] [Finite K] (ds : List ℕ) (order L : ℕ) (b : Prop) (r : ℕ) :=
  let ok := fun i : Idx (bound r) => permitted (Nat.card (rep i)) order b
  let M := aggregate (n := bound r) K ds r.factorial (fun i =>
    if Nat.card (rep i) ≠ 1 ∧ ok i then 1 else 0)
  ∑ j ∈ range (r+1), aggregate (n := bound r) K ds (r.factorial^j)
      (fun i => exactCount (rep i) (ok i) r j) * (L-M).choose (r-j)

theorem factor_formula (hn : ∀ N : Subgroup H, N.Normal)
    (h : Factors K H ds) (b : Prop) (r : ℕ) :
    number H b r = compute K ds (Nat.card H) (pool H b).card b r := by
  rw [evaluate _ r b (catalogue hn _)]
  simp only [evaluation,tableSum,compute,aggregate,mult_correct h,allow,permitted]
  rfl

end
end SubCovers
