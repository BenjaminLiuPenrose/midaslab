module

public import Overgroups.Generators

@[expose] public section

/-!
# The exponent as printed in the preprint

The exponent Ω([G : H]) follows by adjoining elements one at a time. Each strict
enlargement uses at least one prime factor, counted with multiplicity. This
argument does not address the stronger exponent Ω([G : H])/4 + O(1).
-/

namespace Overgroups

open Subgroup ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {G : Type} [Group G] [Finite G]

/-- A padded tuple for the elementary bound. -/
private theorem relative_omega {H K : Subgroup G} (h : H ≤ K) {r : ℕ}
    (hr : Ω (H.relIndex K) ≤ r) : ∃ g : Fin r → G, Relative H K g := by
  induction r using Nat.strong_induction_on generalizing H with
  | ind r ih =>
    by_cases he : K ≤ H
    · exact ⟨fun _ => 1, fun _ => K.one_mem, fun _ hu _ => he.trans hu⟩
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬(K : Set G) ⊆ H from he)
    let L := H ⊔ zpowers x
    have hHL : H ≤ L := le_sup_left
    have hLK : L ≤ K := sup_le h (zpowers_le.mpr hx)
    have hLH : ¬ L ≤ H := fun ht => hx' (ht ((le_sup_right : zpowers x ≤ L) (mem_zpowers x)))
    have h1 : H.relIndex L ≠ 1 := mt Subgroup.relIndex_eq_one.mp hLH
    have h0 : H.relIndex L ≠ 0 := Subgroup.index_ne_zero (H := H.subgroupOf L)
    have hpos : 0 < Ω (H.relIndex L) := cardFactors_pos_iff_one_lt.mpr (by omega)
    rw [← H.relIndex_mul_relIndex L K hHL hLK, cardFactors_mul h0
      (show L.relIndex K ≠ 0 from Subgroup.index_ne_zero (H := L.subgroupOf K))] at hr
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨g, hg, hm⟩ := ih r (by omega) hLK (by omega)
      refine ⟨Fin.cons x g, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hx
        | succ i => simpa using hg i
      · intro U hU hu
        have hxU : x ∈ U := by simpa using hu 0
        apply hm U (sup_le hU (zpowers_le.mpr hxU))
        intro i
        simpa using hu i.succ

/-- The relative generation bound for arbitrary subgroup inclusions. -/
theorem relative_of_omega {L K : Subgroup G} (h : L ≤ K) (r : ℕ)
    (hr : bigOmega (L.relIndex K) ≤ r) : ∃ g : Fin r → G, Relative L K g := by
  apply relative_omega h
  rw [cardFactors_eq_sum_factorization]
  exact hr

/-- The GMS preprint's displayed Conjecture 1.3 with the additive constant dropped. -/
theorem printed_bound (H : Subgroup G) : Nat.card (Set.Ici H) ≤ H.index ^ bigOmega H.index := by
  let f : (Fin (bigOmega H.index) → G ⧸ H) → Set.Ici H :=
    fun c => ⟨decode H H c, show H ≤ decode H H c from le_sup_left⟩
  have hf : Function.Surjective f := by
    rintro ⟨K, hK⟩
    have h : H ≤ K := hK
    have hr : Ω (H.relIndex K) ≤ bigOmega H.index := by
      change Ω (H.relIndex K) ≤ H.index.factorization.sum (fun _ k => k)
      rw [← cardFactors_eq_sum_factorization, ← Subgroup.relIndex_mul_index h,
        cardFactors_mul (show H.relIndex K ≠ 0 from Subgroup.index_ne_zero (H := H.subgroupOf K)) Subgroup.index_ne_zero]
      exact Nat.le_add_right _ _
    obtain ⟨g, hg⟩ := relative_omega h hr
    exact ⟨fun i => QuotientGroup.mk (g i), Subtype.ext (decode_eq le_rfl h hg)⟩
  simpa only [Nat.card_fun, Nat.card_fin, Subgroup.index_eq_card] using Nat.card_le_card_of_surjective f hf

end Overgroups
