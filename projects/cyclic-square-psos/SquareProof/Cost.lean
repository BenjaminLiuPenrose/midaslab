module
public import SquareProof.Counts

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


open scoped Pointwise

def L (n : ℕ) : ℕ := n.divisors.lcm (sigma 1)

variable {n m t p e k : ℕ}

theorem L_pos (hn : 0 < n) : 0 < L n := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun i hi =>
    (sigma_pos 1 i (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 hn).ne').ne'

theorem L_dvd (hn : 0 < n) : L n ∣ t ↔ ∀ d, d ∣ n → sigma 1 d ∣ t := by
  simp [L,Finset.lcm_dvd_iff,Nat.mem_divisors,hn.ne']

theorem good_iff (hn : 0 < n) : Good n ↔ L n ∣ n^2 := (L_dvd hn).symm

theorem mul_L (hn : 0 < n) (h : ∀ d, d ∣ n → m * sigma 1 d ∣ t) :
    m * L n ∣ t := by
  have hm := (dvd_mul_right m (sigma 1 1)).trans (h 1 (one_dvd _))
  rw [← Nat.dvd_div_iff_mul_dvd hm, L_dvd hn]
  exact fun d hd => (Nat.dvd_div_iff_mul_dvd hm).mpr (h d hd)

theorem L_mul (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) :
    L (m*n) = L m * L n := by
  have aux (i j : ℕ) (hi : i ∣ m) (hj : j ∣ n) :
      sigma 1 (i*j) = sigma 1 i * sigma 1 j :=
    isMultiplicative_sigma.map_mul_of_coprime (co.of_dvd hi hj).gcd_eq_one
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd_iff.mpr
    intro d hd
    rw [Nat.divisors_mul] at hd
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_mul.mp hd
    rw [aux i j (Nat.mem_divisors.mp hi).1 (Nat.mem_divisors.mp hj).1]
    exact mul_dvd_mul (Finset.dvd_lcm hi) (Finset.dvd_lcm hj)
  · apply mul_L hn
    intro j hj
    rw [mul_comm]
    apply mul_L hm
    intro i hi
    rw [mul_comm,← aux i j hi hj]
    exact Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨mul_dvd_mul hi hj,(Nat.mul_pos hm hn).ne'⟩)

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)

def block (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.lcm (block p i) (geom p (i+1))

theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e+1), p^i := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom,ih,sum_range_succ _ (e+1)]

theorem block_dvd : block p e ∣ t ↔ ∀ i ≤ e, geom p i ∣ t := by
  induction e with
  | zero => simp [block,geom]
  | succ e ih =>
    rw [block,Nat.lcm_dvd_iff,ih]
    exact ⟨fun h i hi => if he : i = e+1 then he.symm ▸ h.2 else h.1 i (by omega),
      fun h => ⟨fun i hi => h i (by omega),h _ le_rfl⟩⟩

theorem L_pow (hp : Nat.Prime p) (e : ℕ) : L (p^e) = block p e := by
  apply Nat.dvd_antisymm
  · rw [L_dvd (pow_pos hp.pos _)]
    intro d hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    rw [sigma_one_apply_prime_pow hp,← geom_eq]
    exact block_dvd.mp (dvd_refl _) i hi
  · rw [block_dvd]
    intro i hi
    rw [geom_eq,← sigma_one_apply_prime_pow hp]
    exact (L_dvd (pow_pos hp.pos e)).mp (dvd_refl _) _ (pow_dvd_pow _ hi)

theorem first (he : 0 < e) : p+1 ∣ block p e := by
  simpa [geom,add_comm] using (block_dvd.mp (dvd_refl (block p e)) 1 he)

theorem two_geom (hp : Odd p) (k : ℕ) :
    2^k ∣ ∑ i ∈ range (2^k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_two,sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum,← one_add_mul,← mul_two, mul_comm _ 2]
    exact mul_dvd_mul (odd_one.add_odd (hp.pow)).two_dvd ih

theorem budget (hp : Odd p) (h : 2^k ≤ e+1) : 2^k ∣ block p e := by
  have h' : 0 < 2^k := by positivity
  have ht := block_dvd.mp (dvd_refl (block p e)) (2^k-1) (by omega)
  rw [geom_eq,Nat.sub_add_cancel h'] at ht
  exact (two_geom hp k).trans ht

end
end Square
