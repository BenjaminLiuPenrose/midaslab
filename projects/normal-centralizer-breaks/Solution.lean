module
public import BreakingProof.Counts

@[expose] public section
namespace NormalBreak
open Finset Subgroup
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {A : Subgroup G} {S : Finset G} {t : ℕ}

@[simp] theorem coe_pts (A : Subgroup G) : (pts A : Set G) = A := by ext; simp
@[simp] theorem pts_top (G : Type*) [Group G] [Fintype G] : pts (⊤ : Subgroup G) = univ := by
  ext; simp

theorem Cut.dual_sizes (ha : Cut A) : pts (polar (A : Set G)) = high G #(pts A) := by
  simpa only [coe_pts] using ha.tight.polar_high

theorem Cut.recover (ha : Cut A) : pts A = high G #(pts (polar (A : Set G))) := by
  simpa only [ha.1.closed] using ha.dual.dual_sizes

def Test (G : Type*) [Group G] [Fintype G] (t : ℕ) : Prop :=
  let k := #(high G t)
  #(pts (center G)) < k ∧ k < Fintype.card G ∧ #(high G k) = t ∧
  (∑ x ∈ high G t, d x) = ∑ y : G, min k (d y)

theorem test_of_breaking (h : Breaking A) : Test G #(pts (polar (A : Set G))) := by
  obtain ⟨ha,hl,hu⟩ := breaking_iff.mp h
  unfold Test
  rw [← ha.recover]
  refine ⟨card_lt_card (pts_lt.mpr hl), ?_, ?_, ha.tight⟩
  · simpa only [pts_top, card_univ] using card_lt_card (pts_lt.mpr hu)
  · rw [← ha.dual_sizes]

theorem of_test (h : Test G t) :
    Breaking (polar (high G #(high G t) : Set G)) ∧
    pts (polar (high G #(high G t) : Set G)) = high G t := by
  obtain ⟨hl,hu,hk,he⟩ := h
  have ht : Tight (high G t) := he
  have hd := ht.dual
  rw [ht.polar_high] at hd
  have heq := hd.polar_high
  rw [hk] at heq
  let A := polar (high G #(high G t) : Set G)
  have ha : Member A := ⟨_,rfl⟩
  have hA : pts A = high G t := heq
  have ht' : Tight (pts A) := hA.symm ▸ ht
  have hc : Cut A := cut_of_rows ha fun y => by
    simpa only [pts_le] using tight_iff.mp ht' y
  refine ⟨breaking_iff.mpr ⟨hc,?_,?_⟩,heq⟩
  · refine lt_of_le_not_ge (center_le_centralizer _) fun hf => ?_
    have hi := card_le_card (pts_le.mpr hf)
    rw [hA] at hi
    exact hl.not_ge hi
  · refine lt_of_le_not_ge le_top fun hf => ?_
    have hi := card_le_card (pts_le.mpr hf)
    rw [hA, pts_top, card_univ] at hi
    exact hu.not_ge hi

theorem reconstruction (A : Subgroup G) :
    Breaking A ↔ ∃ t : ℕ, Test G t ∧ pts A = high G t := by
  constructor
  · intro h
    exact ⟨_, test_of_breaking h, (breaking_iff.mp h).1.recover⟩
  · rintro ⟨t,ht,he⟩
    obtain ⟨hb,hp⟩ := of_test ht
    rw [← hp] at he
    have he' := le_antisymm (pts_le.mp he.le) (pts_le.mp he.ge)
    exact he'.symm ▸ hb

theorem numerical (G : Type*) [Group G] [Fintype G] :
    (∃ A : Subgroup G, Breaking A) ↔ ∃ t : ℕ, Test G t := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨_,test_of_breaking h⟩
  · rintro ⟨t,h⟩
    exact ⟨_,(of_test h).1⟩

end NormalBreak
