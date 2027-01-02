module
public import SquareProof.Cutoff

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


variable {a b c d e n p q r : ℕ}

structure Packet (n d b : ℕ) : Prop where
  divides : d ∣ n
  weight : 2^b ∣ sigma 1 d

theorem start (n : ℕ) : Packet n 1 0 :=
  ⟨one_dvd _,by simp⟩

theorem Packet.add (h : Packet n d b) (hp : Nat.Prime p) (hd : p ∣ n)
    (co : d.Coprime p) (w : 2^c ∣ p+1) : Packet n (d*p) (b+c) := by
  have eq : sigma 1 p = p+1 := by
    simpa [sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) hp)
  refine ⟨co.mul_dvd_of_dvd_of_dvd h.divides hd,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime co.gcd_eq_one,pow_add,eq]
  exact mul_dvd_mul h.weight w

theorem fromTwo (hg : Good n) (ha : 2^a ∣ n) (hp : p.Prime)
    (h : p ∣ 2^(a+1)-1) : p ∣ n := by
  have ht := hg _ ha
  rw [twoSum] at ht
  exact hp.dvd_of_dvd_pow (h.trans ht)

theorem Packet.push (h : Packet n d b) (hg : Good n) (ha : 2^a ∣ n)
    (hp : Nat.Prime p) (hd : p ∣ 2^(a+1)-1) (co : d.Coprime p)
    (w : 2^c ∣ p+1) : Packet n (d*p) (b+c) :=
  h.add hp (fromTwo hg ha hp hd) co w

theorem Packet.bound (h : Packet (2^a*r) d b) (hg : Good (2^a*r))
    (ho : ¬ 2 ∣ r) : b ≤ 2*a := by
  by_contra! hlt
  exact max_two ho a ((pow_dvd_pow _ hlt).trans (h.weight.trans (hg _ h.divides)))

theorem Packet.support (h : Packet (2^a*r) d (2*a)) (hg : Good (2^a*r))
    (ho : ¬ 2 ∣ r) (hp : p.Prime) (hd : p ∣ r) : p ∣ d := by
  have hne : p ≠ 2 := by rintro rfl; exact ho hd
  by_contra he
  have hw : 2^1 ∣ p+1 := ((hp.odd_of_ne_two hne).add_odd odd_one).two_dvd
  have h' := h.add hp (hd.trans (dvd_mul_left _ _)) (hp.coprime_iff_not_dvd.mpr he).symm hw
  exact (Nat.lt_irrefl _ (h'.bound hg ho))

theorem Packet.exact_odd (h : Packet (2^a*r) d (2*a)) (hg : Good (2^a*r))
    (ho : ¬ 2 ∣ r) (hc : Nat.Coprime d 2) (hr : 0 < r)
    (w : ∀ p : ℕ, p.Prime → p ∣ d → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      q ∣ geom p 2 ∧ ¬ q ∣ d) : r = d := by
  have hd := (hc.pow_right a).dvd_of_dvd_mul_left h.divides
  obtain ⟨s,rfl⟩ := hd
  by_cases hs : s = 1
  · rw [hs,mul_one]
  have hp := Nat.minFac_prime hs
  have hp' := h.support hg ho hp ((Nat.minFac_dvd s).trans (dvd_mul_left s d))
  obtain ⟨q,hq,h2,hq',hne⟩ := w _ hp hp'
  have ht := hg (s.minFac^2) (by
    rw [sq]
    exact (mul_dvd_mul hp' (Nat.minFac_dvd _)).trans (dvd_mul_left _ _))
  rw [sigma_one_apply_prime_pow hp,← geom_eq] at ht
  have hy := hq.dvd_of_dvd_pow (hq'.trans ht)
  have hz := ((hq.coprime_iff_not_dvd.mpr (fun he =>
    h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp he))).pow_right a).dvd_of_dvd_mul_left hy
  exact (hne (h.support hg ho hq hz)).elim

end
end Square
