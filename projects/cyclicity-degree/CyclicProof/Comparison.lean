module

public import CyclicProof.Incidence
public import CyclicProof.Elementary

@[expose] public section

noncomputable section
namespace CyclicProof

variable {G : Type} [Group G] [Finite G] {E : Type} [Group E] [Finite E] {p n k : ℕ}

omit [Finite G] in
theorem order_data (hp : p.Prime) (hG : Nat.card G = p^n) (A : nontriv G) :
    ∃ a : ℕ, 0 < a ∧ Nat.card A.val = p^a := by
  have hd := A.val.card_subgroup_dvd_card
  rw [hG] at hd
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨a, Nat.pos_of_ne_zero ?_, ha⟩
  rintro rfl
  exact A.property.2 (Subgroup.card_eq_one.mp (ha.trans (pow_zero p)))

theorem elem_order [Fact p.Prime] (he : elem p E) (B : nontriv E) : Nat.card B.val = p := by
  obtain ⟨B, h⟩ := B
  rw [nontriv_eq_layer he] at h
  exact h

theorem elem_partition [Fact p.Prime] (he : elem p E) :
    Nat.card E - 1 = Nat.card (nontriv E) * (p - 1) := by
  classical
  have hp : p.Prime := Fact.out
  let := Fintype.ofFinite (nontriv E)
  have h := partition (G := E)
  simp_rw [elem_order he, Nat.totient_prime hp] at h
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card] using h

theorem nontriv_le [Fact p.Prime] (hg : Nat.card G = p ^ n) (hE : Nat.card E = p ^ n)
    (he : elem p E) : Nat.card (nontriv G) ≤ Nat.card (nontriv E) := by
  classical
  have hp : p.Prime := Fact.out
  let := Fintype.ofFinite (nontriv G)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p - 1 from Nat.sub_pos_of_lt hp.one_lt)
  rw [← elem_partition he, hE, ← hg, partition]
  have h (A : nontriv G) (_ : A ∈ Finset.univ) : p - 1 ≤ (Nat.card A.val).totient := by
    obtain ⟨a, ha, hA⟩ := order_data hp hg A
    rw [hA, Nat.totient_prime_pow hp ha]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    using Finset.sum_le_sum h

/-- After division by the number of nonidentity cyclic subgroups, every
nontrivial proper layer has size at most its elementary abelian counterpart. -/
theorem comparison {V : Type} [CommGroup V] [Finite V] [Fact p.Prime]
    (hg : Nat.card G = p ^ n) (hV : Nat.card V = p ^ n) (he : elem p V)
    (h0 : 0 < k) (hk : k < n) :
    Nat.card (layer G (p^k)) * Nat.card (nontriv V) ≤
      Nat.card (layer V (p^k)) * Nat.card (nontriv G) := by
  classical
  have hp : p.Prime := Fact.out
  let := Fintype.ofFinite (nontriv G)
  let := Fintype.ofFinite (nontriv V)
  have pair (A : nontriv G) (B : nontriv V) :
      (Nat.card A.val).totient * Nat.card (above A.val (p^k)) ≤
      (Nat.card B.val).totient * Nat.card (above B.val (p^k)) := by
    obtain ⟨a,ha,hA⟩ := order_data hp hg A
    have hB := elem_order he B
    have h := above_weighted_le hp hg hV he A.val B.val hA
      (b := 1) (by rw [pow_one]; exact hB) ha hk
    rw [hA, Nat.totient_prime_pow hp ha, hB, Nat.totient_prime hp,
      mul_comm (p ^ (a-1)), mul_assoc]
    exact Nat.mul_le_mul_left _ h
  have all (B : nontriv V) (_ : B ∈ Finset.univ) :
      Nat.card (layer G (p^k)) * (p^k - 1) ≤
        Nat.card (nontriv G) * ((Nat.card B.val).totient * Nat.card (above B.val (p^k))) := by
    rw [incidence]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      using Finset.sum_le_sum (s := Finset.univ) (fun A _ => pair A B)
  have hpos : 0 < p^k - 1 := Nat.sub_pos_of_lt (by
    simpa only [pow_zero] using Nat.pow_lt_pow_right hp.one_lt h0)
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [mul_comm _ (Nat.card (nontriv V)),mul_assoc, mul_comm _ (Nat.card (nontriv G)),
    mul_assoc, incidence (G := V)]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    ← Finset.mul_sum] using Finset.sum_le_sum all

end CyclicProof
