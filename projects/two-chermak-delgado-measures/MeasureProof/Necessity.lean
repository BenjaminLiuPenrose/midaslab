module

public import MeasureProof.Reduction

@[expose] public section
open Subgroup

namespace CD

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]


theorem necessity [Finite G] {n : ℕ} (hn : Nat.card G = p ^ n)
    (hpos : 0 < n) (h : Two G) : Odd n := by
  have pg := IsPGroup.of_card hn
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp (fun hs => by
    have e : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩
    exact (one_lt_pow₀ hp.out.one_lt hpos.ne').ne (e.symm.trans hn))
  obtain ⟨z,hz,ho⟩ := central_prime pg
  obtain ⟨B,hb,hm,ma⟩ := maximal_missing z (by
    intro e; rw [e,orderOf_one] at ho; exact hp.out.ne_one ho.symm)
  let C := centralizer (B : Set G)
  let T := B.subgroupOf C
  have tn : T.Normal := normal_of_le_center ker_central
  have qg := (pg.to_subgroup C).to_quotient T
  obtain ⟨k,hk⟩ := qg.exists_card_eq
  obtain ⟨r,nt⟩ := root_condition hb (QuotientGroup.mk'_surjective T)
    (QuotientGroup.ker_mk' T) hz ho hm ma
  have eq : Nat.card B * Nat.card C = Nat.card G := low z hz ho h hm
  have l : ∀ D : Subgroup G, Nat.card G ≤ measure D ∧ measure D ≤ p * Nat.card G := by
    intro D
    have he := Nat.mul_le_mul_right (Nat.card G) hp.out.one_lt.le
    rw [one_mul] at he
    rcases (extremes z hz ho).mp h D with e|e <;> omega
  obtain ⟨i,hi⟩ := quotient_odd hb (QuotientGroup.mk'_surjective T)
    (QuotientGroup.ker_mk' T) qg r eq l hk
  obtain ⟨j,hj⟩ := (pg.to_subgroup B).exists_card_eq
  have en : p^n = p^(j+(k+j)) := by
    rw [← hn, ← eq, T.card_eq_card_quotient_mul_card_subgroup, hk]
    rw [show Nat.card T = Nat.card B from Nat.card_congr (subgroupOfEquivOfLe hb).toEquiv,
      hj,pow_add,pow_add]
  have := Nat.pow_right_injective hp.out.two_le en
  exact ⟨j+i,by omega⟩
end CD
