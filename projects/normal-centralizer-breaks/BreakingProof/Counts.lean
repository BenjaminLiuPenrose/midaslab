module
public import BreakingProof.Classification
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace NormalBreak
open Finset Subgroup
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {A B : Subgroup G} {S : Finset G} {x : G}

noncomputable def pts (A : Subgroup G) : Finset G := univ.filter (· ∈ A)
@[simp] theorem in_pts : x ∈ pts A ↔ x ∈ A := by simp [pts]
theorem pts_le : pts A ⊆ pts B ↔ A ≤ B :=
  ⟨fun h _ hx => in_pts.mp (h (in_pts.mpr hx)), fun h _ hx => in_pts.mpr (h (in_pts.mp hx))⟩

theorem pts_lt : pts A ⊂ pts B ↔ A < B := by
  rw [ssubset_iff_subset_not_subset, lt_iff_le_not_ge, pts_le, pts_le]

noncomputable def d (x : G) := #(pts (row x))
noncomputable def high (G : Type*) [Group G] [Fintype G] (k : ℕ) : Finset G :=
  univ.filter fun x => k ≤ d x
@[simp] theorem in_high {k : ℕ} : x ∈ high G k ↔ k ≤ d x := by simp [high]

def Tight (S : Finset G) : Prop := (∑ x ∈ S, d x) = ∑ y : G, min #S (d y)

theorem swap_sum (S : Finset G) :
    (∑ x ∈ S, d x) = ∑ y : G, #(S ∩ pts (row y)) := by
  have h : ∀ (T : Finset G) (x : G), #(T ∩ pts (row x)) =
      ∑ y ∈ T, if y ∈ row x then 1 else 0 := by
    intro T x
    rw [← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext
    simp
  have hd : ∀ x : G, d x = ∑ y : G, if y ∈ row x then 1 else 0 :=
    fun x => by simpa [d] using h univ x
  simp_rw [hd, h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr symm rfl rfl

theorem tight_iff : Tight S ↔ ∀ y : G, S ⊆ pts (row y) ∨ pts (row y) ⊆ S := by
  unfold Tight d
  rw [← show (∑ x ∈ S, d x) = ∑ x ∈ S, #(pts (row x)) from rfl, swap_sum]
  rw [sum_eq_sum_iff_of_le (fun y _ => le_min (card_le_card inter_subset_left)
    (card_le_card inter_subset_right))]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun y => ?_
  constructor
  · intro h
    rcases le_total #S #(pts (row y)) with hl|hl
    · rw [min_eq_left hl] at h
      exact .inl (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h.ge))
    · rw [min_eq_right hl] at h
      exact .inr (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h.ge))
  · rintro (hl|hl)
    · rw [inter_eq_left.mpr hl, min_eq_left (card_le_card hl)]
    · rw [inter_eq_right.mpr hl, min_eq_right (card_le_card hl)]

theorem Tight.polar_high (h : Tight S) : pts (polar (S : Set G)) = high G #S := by
  ext y
  rw [in_pts, in_high, mem_polar]
  have hp : (S : Set G) ⊆ row y ↔ S ⊆ pts (row y) :=
    ⟨fun h' _ hx => in_pts.mpr (h' hx), fun h' _ hx => in_pts.mp (h' hx)⟩
  rw [hp]
  refine ⟨card_le_card, fun hl => ?_⟩
  rcases tight_iff.mp h y with h'|h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' hl).ge

theorem Tight.dual (h : Tight S) : Tight (pts (polar (S : Set G))) := by
  refine tight_iff.mpr fun y => ?_
  by_cases hy : y ∈ S
  · exact .inl (pts_le.mpr (anti (Set.singleton_subset_iff.mpr hy)))
  · refine .inr fun x hx => in_pts.mpr (mem_polar.mpr fun z hz => ?_)
    have hx' : y ∈ pts (row x) := in_pts.mpr (symm.mp (in_pts.mp hx))
    exact in_pts.mp (((tight_iff.mp h x).resolve_right fun hl => hy (hl hx')) hz)

theorem Cut.tight (ha : Cut A) : Tight (pts A) := by
  refine tight_iff.mpr fun y => ?_
  rw [pts_le, pts_le]
  exact ha.2 _ ⟨_,rfl⟩

end NormalBreak
