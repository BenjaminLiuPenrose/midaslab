module

public import Overgroups.Generators

@[expose] public section

/-! Lifting relative generators through an abelian minimal normal subgroup. -/

namespace Overgroups
open Subgroup

private theorem complement_of_proper_supplement {G : Type} [Group G]
    (N M : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (hs : N ⊔ M = ⊤) (hm : ¬ (⊤ : Subgroup G) ≤ M) : N.IsComplement' M := by
  have hn : (N ⊓ M).Normal := by
    rw [← normalizer_eq_top_iff, ← top_le_iff]
    refine le_trans (le_of_eq hs.symm) (sup_le ?_ ?_)
    · exact (N.le_centralizer.trans (centralizer_le (show (↑(N ⊓ M) : Set G) ⊆ N
        from fun _ hx => hx.1))).trans (centralizer_le_normalizer _)
    · exact (le_inf le_normalizer_of_normal M.le_normalizer).trans
        inf_normalizer_le_normalizer_inf
  have hd : N ⊓ M = ⊥ := by
    rcases hmin _ hn inf_le_left with h | h
    · exact h
    · exact (hm ((le_of_eq hs.symm).trans
        (sup_le ((le_of_eq h.symm).trans inf_le_right) le_rfl))).elim
  apply isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hd)
  rw [← normal_mul N M, hs, coe_top]

/-- Each failed lift belongs to a complement containing H. Such a complement
determines the lift uniquely, since N meets it trivially. -/
theorem lift_relative {G : Type} [Group G] [Finite G] (N H : Subgroup G)
    [N.Normal] [IsMulCommutative N]
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    {b : ℕ} (f : Fin b → G) (hf : Relative (H ⊔ N) ⊤ f)
    (hc : Nat.card {M : Subgroup G // H ≤ M ∧ N.IsComplement' M} < Nat.card N ^ b) :
    ∃ g : Fin b → G, Relative H ⊤ g := by
  classical
  by_contra fail
  have bad (t : Fin b → N) : ∃ M : {M : Subgroup G // H ≤ M ∧ N.IsComplement' M},
      ∀ i, (t i : G) * f i ∈ M.val := by
    have h : ¬ ∀ M : Subgroup G, H ≤ M → (∀ i, (t i : G) * f i ∈ M) → ⊤ ≤ M :=
      fun h => fail ⟨fun i => (t i : G) * f i, fun _ => mem_top _, h⟩
    push Not at h
    obtain ⟨M, hH, ht, hm⟩ := h
    have hs : N ⊔ M = ⊤ := by
      apply top_unique
      apply hf.2 _ (sup_le (hH.trans le_sup_right) le_sup_left)
      intro i
      have h₁ : (t i : G) ∈ N ⊔ M := (show N ≤ N ⊔ M from le_sup_left) (t i).property
      have h₂ : (t i : G) * f i ∈ N ⊔ M := (show M ≤ N ⊔ M from le_sup_right) (ht i)
      simpa using (N ⊔ M).mul_mem ((N ⊔ M).inv_mem h₁) h₂
    exact ⟨⟨M, hH, complement_of_proper_supplement N M hmin hs hm⟩, ht⟩
  choose M hM using bad
  have hi : Function.Injective M := by
    intro t u h
    funext i
    have hu := hM u i
    rw [← h] at hu
    have he : (t i : G) * (u i : G)⁻¹ ∈ N ⊓ (M t).val := by
      refine ⟨N.mul_mem (t i).property (N.inv_mem (u i).property), ?_⟩
      simpa [mul_assoc] using (M t).val.mul_mem (hM t i) ((M t).val.inv_mem hu)
    rw [(M t).property.2.isCompl.inf_eq_bot, mem_bot] at he
    exact Subtype.ext (mul_inv_eq_one.mp he)
  have hle := Nat.card_le_card_of_injective M hi
  rw [Nat.card_fun, Nat.card_fin] at hle
  exact hc.not_ge hle

end Overgroups
