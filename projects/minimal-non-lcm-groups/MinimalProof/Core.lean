module
public import MinimalProof.Pairs

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}

theorem eq_of_idx (h : A ≤ B) (hh : A.index ≤ B.index) : A = B := by
  apply Subgroup.eq_of_le_of_card_ge h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B.index from B.index_pos)
  rw [B.index_mul_card,← A.index_mul_card]
  exact Nat.mul_le_mul_right _ hh

theorem inf_index (hg : IsPGroup p G) (ha : IsCoatom A) (hb : IsCoatom B) (hne : A ≠ B) :
    (A ⊓ B).index = p^2 := by
  have na := norm hg ha
  have ht : A ⊔ B = ⊤ := ha.2 _ (lt_of_le_not_ge le_sup_left (fun h =>
    hne (eq_of_idx (le_sup_right.trans h) (by rw [idx hg ha,idx hg hb])).symm))
  rw [index_inf,← relIndex_sup_left,ht,relIndex_top_right,idx hg ha,idx hg hb,sq]

theorem core_pair (hg : IsPGroup p G) (gen : Pair x y)
    (ha : IsCoatom A) (hb : IsCoatom B) (hx : x ∈ A) (hy : y ∈ B) :
    frattini G = A ⊓ B := by
  refine le_antisymm (le_inf (frattini_le_coatom ha) (frattini_le_coatom hb)) ?_
  unfold frattini Order.radical
  refine le_iInf fun M => le_iInf fun hm => ?_
  change IsCoatom M at hm
  by_cases hm' : M = A
  · rw [hm']; exact inf_le_left
  have hle : A ⊓ M ≤ A ⊓ B := by
    intro z hz
    refine ⟨hz.1,?_⟩
    by_contra hn
    have hgen := (swap hg gen.flip hb hy hn).flip
    exact hm' (le_antisymm (only_max hg hgen hm ha hz.2 hz.1)
      (only_max hg hgen ha hm hz.1 hz.2))
  have ne : A ≠ B := fun e => avoid gen ha hx (e.symm ▸ hy)
  rw [← eq_of_idx hle (by rw [inf_index hg ha hm (Ne.symm hm'),inf_index hg ha hb ne])]
  exact inf_le_right

theorem core_index (hg : IsPGroup p G) (gen : Pair x y)
    (ha : IsCoatom A) (hb : IsCoatom B) (hx : x ∈ A) (hy : y ∈ B) :
    (frattini G).index = p^2 := by
  rw [core_pair hg gen ha hb hx hy]
  exact inf_index hg ha hb (fun e => avoid gen ha hx (e.symm ▸ hy))

theorem core_eq (hg : IsPGroup p G) (hc : (frattini G).index = p^2)
    (ha : IsCoatom A) (hb : IsCoatom B) (hne : A ≠ B) : frattini G = A ⊓ B :=
  eq_of_idx (le_inf (frattini_le_coatom ha) (frattini_le_coatom hb))
    (by rw [hc,inf_index hg ha hb hne])

end LCMBound
end
