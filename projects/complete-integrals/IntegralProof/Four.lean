module
public import IntegralProof.Pairs
open Subgroup alternatingGroup
namespace IntegralTest

public abbrev Alt4 : Subgroup Sym4 := alternatingGroup (Fin 4)

private theorem n4 : Nat.card (Fin 4) = 4 := by simp

public theorem alt_card : Nat.card Alt4 = 12 := card_of_card_eq_four n4

public theorem alt_derived : Nat.card (_root_.commutator Alt4) = 4 := by
  rw [← kleinFour_eq_commutator n4, kleinFour_card_of_card_eq_four n4]

public theorem alt_nonabelian : ¬ IsMulCommutative Alt4 := by
  intro h
  have c := alt_derived
  have e : _root_.commutator Alt4 = ⊥ := commutator_self_eq_bot_iff.mpr (by
    apply isMulCommutative_iff.mpr
    intro a b
    exact Subtype.ext (h.is_comm.comm _ _))
  rw [e, Subgroup.card_bot] at c
  contradiction

public theorem sym_derived : ⁅(⊤ : Subgroup Sym4),(⊤ : Subgroup Sym4)⁆ = Alt4 := by
  let D := ⁅(⊤ : Subgroup Sym4),(⊤ : Subgroup Sym4)⁆
  have f : 4 ∣ Nat.card D := by
    have m : ⁅Alt4,Alt4⁆ ≤ D := commutator_mono le_top le_top
    have d := card_dvd_of_le m
    rw [← map_subtype_commutator] at d
    have e := (_root_.commutator Alt4).equivMapOfInjective Alt4.subtype Alt4.subtype_injective
    rwa [← Nat.card_congr e.toEquiv, alt_derived] at d
  have t : 3 ∣ Nat.card D := by
    obtain ⟨K,hK⟩ := small_witness 3 (Or.inr rfl)
    rw [← hK]
    exact card_dvd_of_le (commutator_mono le_top le_top)
  apply eq_of_le_of_card_ge alternatingGroup.commutator_perm_le
  change Nat.card Alt4 ≤ Nat.card D
  rw [alt_card]
  have hp := Nat.card_pos (α := D)
  omega

private theorem no_six (U : Subgroup Alt4) (h : Nat.card U = 6) : False := by
  have i := U.card_mul_index
  rw [h,alt_card] at i
  have idx : U.index = 2 := by omega
  have := normal_of_index_eq_two idx
  have le : _root_.commutator Alt4 ≤ U := by
    apply Normal.quotient_commutative_iff_commutator_le.mp
    rw [index_eq_card] at idx
    exact (isCyclic_of_prime_card idx).isMulCommutative
  have d := card_dvd_of_le le
  rw [alt_derived,h] at d
  contradiction

private theorem order_four (U : Subgroup Alt4) (h : Nat.card U = 4) :
    U = _root_.commutator Alt4 := by
  obtain ⟨S,hs⟩ := (IsPGroup.of_card (p := 2) (n := 2) h).exists_le_sylow
  rw [two_sylow_eq_kleinFour_of_card_eq_four n4 S, kleinFour_eq_commutator n4] at hs
  exact eq_of_le_of_card_ge hs (by rw [alt_derived,h])

public theorem alt_subgroups (U : Subgroup Alt4) :
    ∃ K : Subgroup Sym4, Nonempty (U ≃* ↥⁅K,K⁆) := by
  have d := U.card_subgroup_dvd_card
  rw [alt_card] at d
  have cases : Nat.card U = 1 ∨ (Nat.card U = 2 ∨ Nat.card U = 3) ∨
      Nat.card U = 4 ∨ Nat.card U = 6 ∨ Nat.card U = 12 := by
    have b := Nat.le_of_dvd (by decide : 0 < 12) d
    interval_cases Nat.card U <;> first | contradiction | omega
  rcases cases with h|h|h|h|h
  · refine ⟨⊥, ?_⟩
    rw [(eq_bot_iff_card U).mpr h, commutator_bot_left]
    exact ⟨mulEquivOfCyclicCardEq (by simp)⟩
  · obtain ⟨K,hK⟩ := small_witness _ h
    have : Fact (Nat.card U).Prime := ⟨by rcases h with h|h <;> rw [h] <;> decide⟩
    have := isCyclic_of_prime_card (α := U) rfl
    have := isCyclic_of_prime_card hK
    exact ⟨K, ⟨mulEquivOfCyclicCardEq hK.symm⟩⟩
  · refine ⟨Alt4, ?_⟩
    rw [order_four U h, ← map_subtype_commutator]
    exact ⟨(_root_.commutator Alt4).equivMapOfInjective Alt4.subtype Alt4.subtype_injective⟩
  · exact (no_six U h).elim
  · refine ⟨⊤, ?_⟩
    rw [sym_derived, (card_eq_iff_eq_top U).mp (h.trans alt_card.symm)]
    exact ⟨Subgroup.topEquiv⟩

end IntegralTest
