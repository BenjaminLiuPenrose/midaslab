module
public import SquareProof.Complete

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


variable {a d n r u b : ℕ}

theorem twoSum (a : ℕ) : sigma 1 (2^a) = 2^(a+1)-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have e := geom_sum_mul_add (1:ℕ) (a+1)
  rw [mul_one] at e
  exact Nat.eq_sub_of_add_eq e

theorem odd_dvd (h : Good n) (hd : 0 < d) (ho : ¬ 2 ∣ d)
    (ha : 2^a ∣ n) (hb : (d^2).totient ≤ a+1) : d ∣ n := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_right 2
  have he := Nat.ModEq.pow_totient hc
  have ht := Nat.totient_pos.mpr (pow_pos hd 2)
  apply (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
  have h' := h (2^((d^2).totient-1)) ((pow_dvd_pow 2 (by omega)).trans ha)
  rw [twoSum,Nat.sub_add_cancel ht] at h'
  exact ((Nat.modEq_iff_dvd' (show 1 ≤ 2^(d^2).totient from Nat.one_le_pow _ _ (by decide))).mp he.symm).trans h'

def exceptions (b u : ℕ) :=
  ((range (max b (u^2).totient)).biUnion answers).filter (fun x => ¬ 2^b*u ∣ x)

theorem exceptions_iff (hn : 0 < n) (hu : 0 < u) (ho : ¬ 2 ∣ u) :
    n ∈ exceptions b u ↔ Good n ∧ ¬ 2^b*u ∣ n := by
  rw [exceptions,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨⟨a,_,h⟩,hd⟩
    exact ⟨((membership hn).mp h).1,hd⟩
  · rintro ⟨h,hd⟩
    obtain ⟨a,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
    have ha : 2^a ∣ n := ⟨r,he⟩
    refine ⟨⟨a,mem_range.mpr ?_,(membership hn).mpr ⟨h,r,hr,he⟩⟩,hd⟩
    by_contra! hc
    exact hd (((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left b).mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow _ (by omega)).trans ha) (odd_dvd h hu ho ha (by omega)))

theorem finite_exceptions (hd : 0 < d) :
    {n : ℕ | 0 < n ∧ Good n ∧ ¬ d ∣ n}.Finite := by
  obtain ⟨b,u,ho,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by decide)
  have hu := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hd
  exact (exceptions b u).finite_toSet.subset fun n hn =>
    (exceptions_iff hn.1 hu ho).mpr hn.2

end
end Square
