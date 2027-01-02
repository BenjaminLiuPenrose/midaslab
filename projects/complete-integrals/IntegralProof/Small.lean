module
public import IntegralProof.Normal

open Subgroup
namespace IntegralTest

variable {G : Type*} [Group G] [Finite G]

private theorem cauchy_half {p : ℕ} [Fact p.Prime] (h : Nat.card G = p * 2) :
    ∃ x : G, orderOf x * 2 = Nat.card G := by
  let := Fintype.ofFinite G
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) p
    (by rw [← Nat.card_eq_fintype_card, h]; exact dvd_mul_right _ _)
  exact ⟨x, by rw [hx,h]⟩

private theorem eight_half (hn : ¬ IsMulCommutative G) (h : Nat.card G = 8) :
    ∃ x : G, orderOf x * 2 = Nat.card G := by
  have ex : ∃ x : G, x ^ 2 ≠ 1 := by
    by_contra! h2
    have hi (x : G) : x⁻¹ = x := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, h2])
    apply hn
    apply isMulCommutative_iff.mpr
    intro a b
    calc
      a * b = (a * b)⁻¹ := (hi _).symm
      _ = b * a := by rw [mul_inv_rev, hi, hi]
  obtain ⟨x,hx⟩ := ex
  have hd := _root_.orderOf_dvd_natCard x
  have hn8 : orderOf x ≠ Nat.card G := fun e =>
    hn (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x,e⟩).isMulCommutative
  have hn2 := mt orderOf_dvd_iff_pow_eq_one.mp hx
  rw [h] at hd hn8
  have le := Nat.le_of_dvd (by decide : 0 < 8) hd
  refine ⟨x, ?_⟩
  rw [h]
  interval_cases orderOf x <;> first | rfl | contradiction

public theorem small_nonabelian (hn : ¬ IsMulCommutative G) (h : Nat.card G < 12) :
    ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  have np : ¬ (Nat.card G).Prime := by
    intro hp
    let : Fact (Nat.card G).Prime := ⟨hp⟩
    exact hn (isCyclic_of_prime_card (α := G) rfl).isMulCommutative
  have n1 : Nat.card G ≠ 1 := by
    intro e
    have := (Nat.card_eq_one_iff_unique.mp e).1
    exact hn (isMulCommutative_iff.mpr fun _ _ => Subsingleton.elim _ _)
  have n4 : Nat.card G ≠ 4 := fun e =>
    hn (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) e)
  have n9 : Nat.card G ≠ 9 := fun e =>
    hn (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) e)
  have n0 := Nat.card_pos (α := G)
  have cases : Nat.card G = 6 ∨ Nat.card G = 8 ∨ Nat.card G = 10 := by
    interval_cases Nat.card G <;> norm_num at *
  obtain ⟨x,hx⟩ : ∃ x : G, orderOf x * 2 = Nat.card G := by
    rcases cases with h6|h8|h10
    · exact cauchy_half (p := 3) h6
    · exact eight_half hn h8
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact cauchy_half (p := 5) h10
  refine ⟨zpowers x, isCyclic_zpowers x, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := zpowers x))
  rw [card_mul_index, Nat.card_zpowers, hx]

end IntegralTest
