module
public import DensityProof.Step

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

variable {n p q : ℕ}

theorem common_bound (hn : 2 ≤ n) (hq : 2 ≤ q) :
    (q : ℝ) ≤ common n q := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have g : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold common
  nlinarith

theorem bounds (hn : 2 ≤ n) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    1 / (p : ℝ) / (2 * n) ≤ increment n p q ∧
    increment n p q ≤ 1 / ((p : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have g : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have j : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hj : (0 : ℝ) < p - 1 := by linarith
  have hc : 0 < common n q := by linarith [common_bound hn hq]
  have h1 : (0 : ℝ) < n := by linarith
  have h2 : (0 : ℝ) < p := by linarith
  unfold increment
  constructor
  · field_simp
    have he : common n q ≤ ((q : ℝ) - 1) * (2*n) := by
      unfold common
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right he h2.le]
  · field_simp
    linarith [common_bound hn hq]

theorem next_score (hn : 2 ≤ n) (hp : p.Prime) (hcp : p.Coprime n)
    {m : ℕ} (hm : p.Coprime m)
    {G : Type} [Group G] [Fintype G] (hx : ∀ x : G, orderOf x ∣ n * m) :
    ∃ (K : Type) (_ : Group K) (_ : Fintype K) (d : ℝ),
      (∀ x : K, orderOf x ∣ n * (p * m)) ∧ score n K = score n G * (1 + d) ∧
      1 / (p : ℝ) / (2 * n) ≤ d ∧ d ≤ 1 / ((p : ℝ) - 1) := by
  obtain ⟨H,hH,hF,D,q,hb⟩ := make_block hp (by omega) hcp
  have hq := hb.many
  refine ⟨G × H,inferInstance,inferInstance,increment n p q,?_,?_,bounds hn hp.two_le hq⟩
  · intro y
    rw [Prod.orderOf,Nat.mul_left_comm n p m]
    apply Nat.lcm_dvd ((hx _).trans (dvd_mul_left _ _))
    by_cases h : D y.2
    · rw [hb.inside _ h]
      exact dvd_mul_right _ _
    · exact (hb.outside _ h).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  · apply score_step hb hp
    · intro x
      exact (hcp.mul_right hm).of_dvd_right (Nat.lcm_dvd (hx x) (dvd_mul_right _ _))
    · exact lt_of_lt_of_le (by exact_mod_cast (show 0 < q by omega)) (common_bound hn hq)

end OrderDensity
end
