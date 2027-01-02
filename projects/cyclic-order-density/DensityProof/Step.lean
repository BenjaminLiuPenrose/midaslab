module
public import DensityProof.Block
public import DensityProof.Closure

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

variable {n p q : ℕ} {H : Type} [Group H] [Fintype H] {D : H → Prop}

def common (n q : ℕ) : ℝ := (q : ℝ) * n - (q - 1 : ℝ)
def increment (n p q : ℕ) : ℝ := ((q : ℝ) - 1) / (p - 1 : ℝ) / common n q

theorem split_sum (hb : Block n p H D q) (f : H → ℝ) (a b : ℝ)
    (ha : ∀ y, ¬D y → f y = a) (hc : ∀ y, D y → f y = b) :
    ∑ y, f y = common n q * a + ((q : ℝ) - 1) * b := by
  have e (y : H) : f y = a + if D y then b-a else 0 := by
    split
    · rw [hc _ ‹_›]; ring
    · simp [ha _ ‹_›]
  have sz := hb.size
  have ct := hb.rare
  rw [Nat.card_eq_fintype_card] at sz ct
  rw [Fintype.card_subtype] at ct
  have hq := hb.many
  simp only [e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sz,
    ← sum_filter,ct,Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one,Nat.cast_mul,common]
  ring

variable {G : Type} [Group G] [Fintype G]

theorem expand (hb : Block n p H D q)
    (hcop : ∀ x : G, p.Coprime ((orderOf x).lcm n))
    (f : ℕ → ℝ) :
    mass n (G × H) f = common n q * mass n G f +
      ((q : ℝ) - 1) * ∑ x : G, f (((orderOf x).lcm n) * p) := by
  unfold mass
  rw [Fintype.sum_prod_type,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => split_sum hb _ _ _ ?_ ?_
  · intro y hy
    simp only [Prod.orderOf,Nat.lcm_assoc,Nat.lcm_eq_right (hb.outside y hy)]
  · intro y hy
    simp only [Prod.orderOf,hb.inside y hy,Nat.lcm_assoc,Nat.lcm_comm p n]
    rw [← Nat.lcm_assoc,(hcop x).symm.lcm_eq_mul]

theorem score_step (hb : Block n p H D q) (hp : p.Prime)
    (hcop : ∀ x : G, p.Coprime ((orderOf x).lcm n)) (ha : 0 < common n q) :
    score n (G × H) = score n G * (1 + increment n p q) := by
  have ew (x : G) : weight (((orderOf x).lcm n) * p) =
      weight ((orderOf x).lcm n) * ((p : ℝ)-1)⁻¹ := by
    rw [weight,weight,Nat.totient_mul (hcop x).symm,Nat.totient_prime hp,
      Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one,mul_inv]
  have eu (x : G) : hit n (((orderOf x).lcm n) * p) = 0 := by
    apply ite_eq_right
    intro h
    have d : p ∣ (orderOf x).lcm n * p := dvd_mul_left _ _
    rcases h with h|h
    · rw [h,Nat.dvd_one] at d
      exact hp.ne_one d
    · rw [h] at d
      exact hp.coprime_iff_not_dvd.mp (hcop x) (d.trans (Nat.dvd_lcm_right _ _))
  rw [score,score,expand hb hcop,expand hb hcop]
  simp only [ew,eu,← sum_mul,sum_const_zero,mul_zero,add_zero]
  unfold mass increment
  simp only [div_eq_mul_inv,mul_inv]
  field_simp


end OrderDensity
end
