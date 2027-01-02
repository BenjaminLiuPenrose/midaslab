module
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Sharp
open Equiv Equiv.Perm Subgroup Monoid MulAction

abbrev I := Fin 6
abbrev A := alternatingGroup I

theorem cardA : Nat.card A = 360 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem exp5 {X : Type*} [Fintype X] [DecidableEq X] (g : Perm X)
    (he : sign g = 1) (hc : g.support.card ≤ 5) : orderOf g ∣ 30 := by
  rw [← lcm_cycleType, Multiset.lcm_dvd]
  intro n hn
  have hl := (le_card_support_of_mem_cycleType hn).trans hc
  have hh := one_lt_of_mem_cycleType hn
  interval_cases n <;> try decide
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hn
  have hb := g.sum_cycleType.trans_le hc
  rw [ht, Multiset.sum_cons] at hb
  have tz : t = 0 := by
    by_contra h
    obtain ⟨m,hm⟩ := Multiset.exists_mem_of_ne_zero h
    have lt := one_lt_of_mem_cycleType (σ := g) (n := m) (by simp [ht, hm])
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.sum_cons] at hb
    omega
  rw [sign_of_cycleType, ht,tz] at he
  revert he
  decide

theorem upperA : exponent A ∣ 60 := by
  rw [exponent_dvd_iff_forall_pow_eq_one]
  intro g
  rw [← orderOf_dvd_iff_pow_eq_one, ← Subgroup.orderOf_coe, ← lcm_cycleType, Multiset.lcm_dvd]
  intro n hn
  have hl := (le_card_support_of_mem_cycleType hn).trans (Finset.card_le_univ _)
  rw [Fintype.card_fin] at hl
  have hh := one_lt_of_mem_cycleType hn
  interval_cases n <;> decide

theorem core {G : Type*} [Group G] [IsSimpleGroup G] {H : Subgroup G}
    (h : H ≠ ⊤) : H.normalCore = ⊥ := by
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
  exact fun e => h (top_unique (e ▸ H.normalCore_le))

theorem low_index {G : Type*} [Group G] [IsSimpleGroup G] [Finite G]
    {H : Subgroup G} (h : H ≠ ⊤) : Nat.card G ≤ H.index.factorial := by
  simpa [core h] using H.index_normalCore_le_factorial_index

theorem small {H : Subgroup A} (ht : H ≠ ⊤) (hl : H.index ≤ 6) :
    exponent H ∣ 30 := by
  classical
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp [I])
  have ei : H.index = 6 := by
    by_contra h
    have hm := (low_index ht).trans (Nat.factorial_le (show H.index ≤ 5 by omega))
    rw [cardA] at hm
    revert hm
    decide
  let X := A ⧸ H
  let := Fintype.ofFinite X
  have cx : Nat.card X = 6 := (H.index_eq_card.symm.trans ei)
  let f := toPermHom A X
  have inj : Function.Injective f := f.ker_eq_bot_iff.mp (H.normalCore_eq_ker ▸ core ht)
  have cf : Nat.card f.range = 360 := (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm.trans cardA
  have ix := f.range.index_mul_card
  rw [cf, Nat.card_perm, cx, show Nat.factorial 6 = 720 by decide] at ix
  have alt := eq_alternatingGroup_of_index_eq_two (show f.range.index = 2 by omega)
  rw [exponent_dvd_iff_forall_pow_eq_one]
  intro x
  rw [← orderOf_dvd_iff_pow_eq_one, ← Subgroup.orderOf_coe, ← orderOf_injective f inj]
  have hs : f x ∈ f.range := ⟨_,rfl⟩
  rw [alt] at hs
  apply exp5 _ (mem_alternatingGroup.mp hs)
  let pt : X := ↑(1 : A)
  have fixed : f x pt = pt := by
    change (x : A) • (↑(1 : A) : A ⧸ H) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.mpr (by simp [x.property])
  have ne : pt ∉ (f x).support := by simp [fixed]
  have lt := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
    ⟨pt, Finset.mem_univ _, ne⟩)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, cx] at lt
  exact Nat.le_of_lt_succ lt

end Sharp
