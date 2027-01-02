module
public import Mathlib

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


def Covers (s : Finset (Subgroup G)) : Prop := ∀ x : G, ∃ H ∈ s, x ∈ H

theorem slice (K : Subgroup G) (x : G) (s : Finset (Subgroup G))
    (h : ∀ g ∈ K, ∃ H ∈ s, x*g ∈ H) :
    ∃ H ∈ s, H.relIndex K ≤ s.card := by
  let := Fintype.ofFinite G
  let F (H : Subgroup G) := univ.filter fun g : G => g ∈ K ∧ x*g ∈ H
  have e (H : Subgroup G) : (F H).card ≤ Nat.card (H ⊓ K : Subgroup G) := by
    by_cases h' : (F H).Nonempty
    · obtain ⟨a,ha⟩ := h'
      obtain ⟨ak,ah⟩ := (mem_filter.mp ha).2
      have sub : (a⁻¹ * ·) '' (F H : Set G) ⊆ (↑(H ⊓ K) : Set G) := by
        rintro _ ⟨g,hg,rfl⟩
        obtain ⟨gk,gh⟩ := (mem_filter.mp hg).2
        exact ⟨by simpa [mul_assoc] using H.mul_mem (H.inv_mem ah) gh,K.mul_mem (K.inv_mem ak) gk⟩
      have hs := Set.ncard_le_ncard sub
      rw [Set.ncard_image_of_injective _ (mul_right_injective _),Set.ncard_coe_finset,← Nat.card_coe_set_eq] at hs
      exact hs
    · simp [not_nonempty_iff_eq_empty.mp h']
  obtain ⟨J,hJ,_⟩ := h 1 K.one_mem
  obtain ⟨H,hH,hm⟩ := s.exists_max_image (fun U => Nat.card (U ⊓ K : Subgroup G)) ⟨J,hJ⟩
  have sub : (K : Set G) ⊆ (↑(s.biUnion F) : Set G) := by
    intro g hg
    obtain ⟨U,hU,hu⟩ := h g hg
    exact mem_biUnion.mpr ⟨U,hU,mem_filter.mpr ⟨mem_univ _,hg,hu⟩⟩
  refine ⟨H,hH,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := ↥(H ⊓ K : Subgroup G)))
  rw [Subgroup.relIndex_mul_card]
  have hcard := Set.ncard_le_ncard sub
  rw [← Nat.card_coe_set_eq,Set.ncard_coe_finset] at hcard
  exact (hcard.trans card_biUnion_le).trans ((sum_le_sum fun U hU =>
    (e U).trans (hm U hU)).trans (by rw [sum_const,smul_eq_mul]))

theorem hit (x : G) (s : Finset (Subgroup G)) (K : Subgroup G)
    (h : ∀ g ∈ K, ∃ H ∈ s, x*g ∈ H) :
    ∃ H ∈ s, x ∈ H ∧ H.index ≤ s.card.factorial * K.index := by
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    obtain ⟨H,hH,hle⟩ := slice K x s h
    have hcard : 0 < s.card := card_pos.mpr ⟨_,hH⟩
    have e : (s.card-1).factorial * s.card = s.card.factorial := by
      rw [mul_comm]
      conv => rhs; rw [← Nat.sub_add_cancel hcard,Nat.factorial_succ]
      rw [Nat.sub_add_cancel hcard]
    by_cases hx : x ∈ H
    · refine ⟨H,hH,hx,?_⟩
      have le : H.index ≤ (H ⊓ K : Subgroup G).index :=
        Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le inf_le_left)
      rw [Subgroup.index_inf] at le
      exact le.trans (Nat.mul_le_mul_right _ (hle.trans (by
        rw [← e]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))))
    have sub (g : G) (hg : g ∈ H ⊓ K) : ∃ U ∈ s.erase H, x*g ∈ U := by
      obtain ⟨U,hU,hu⟩ := h g hg.2
      have ne : U ≠ H := by
        rintro rfl
        exact hx (by simpa using U.mul_mem hu (U.inv_mem hg.1))
      exact ⟨U,mem_erase.mpr ⟨ne,hU⟩,hu⟩
    obtain ⟨U,hU,hxU,hu⟩ := ih _ (erase_ssubset hH) _ sub
    refine ⟨U,(mem_erase.mp hU).2,hxU,hu.trans ?_⟩
    rw [card_erase_of_mem hH,Subgroup.index_inf,← mul_assoc,← e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)

theorem cutoff {r : ℕ} {s : Finset (Subgroup G)} (hs : s.card ≤ r) :
    Covers s ↔ Covers (s.filter fun H => H.index ≤ r.factorial) := by
  constructor
  · intro h x
    obtain ⟨H,hH,hx,hi⟩ := hit x s ⊤ (by intro g _; exact h _)
    simp only [Subgroup.index_top,mul_one] at hi
    exact ⟨H,mem_filter.mpr ⟨hH,hi.trans (Nat.factorial_le hs)⟩,hx⟩
  · intro h x
    obtain ⟨H,hH,hx⟩ := h x
    exact ⟨H,(mem_filter.mp hH).1,hx⟩

end
end SubCovers
