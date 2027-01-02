module
public import SquareProof.Cost

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


def Above (b n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → b < p
def Below (b n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ b

def spare (m D : ℕ) := m^2 / Nat.gcd (m^2) D
def due (m D : ℕ) := D / Nat.gcd (m^2) D

variable {b n m p e r D t : ℕ}

theorem separate (a : Below b m) (c : Above b n) : m.Coprime n :=
  Nat.coprime_of_dvd fun p hp hm hn => (c p hp hn).not_ge (a p hp hm)

theorem below_mul (a : Below b m) (h : b < p) (hp : p.Prime) (e : ℕ) :
    Below p (m*p^e) := by
  intro q hq hd
  rcases hq.dvd_mul.mp hd with d|d
  · exact (a q hq d).trans h.le
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)).le

theorem splitOff (hn : 0 < n) (h1 : n ≠ 1) (a : Above b n) :
    ∃ p e r : ℕ, p.Prime ∧ b < p ∧ 0 < e ∧ 0 < r ∧ Above p r ∧ n = p^e*r := by
  have hp := Nat.minFac_prime h1
  have hd := Nat.minFac_dvd n
  obtain ⟨e,r,hr,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' _ hp.ne_one
  refine ⟨_,e,r,hp,a _ hp hd,?_,Nat.pos_of_dvd_of_pos ⟨_,eq.trans (mul_comm _ _)⟩ hn,?_,eq⟩
  · by_contra! he
    apply hr
    simpa [show e = 0 by omega] using (show n.minFac ∣ n.minFac ^ e*r from eq ▸ hd)
  · intro q hq h
    have qd : q ∣ n := h.trans ⟨_,eq.trans (mul_comm _ _)⟩
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le qd) (fun he => hr (he.symm ▸ h))

theorem next_factor (ha : Above p r) (hp : p.Prime) (h : 2 < p) (e : ℕ) :
    (p+1).Coprime (p^e*r) := by
  apply Nat.coprime_of_dvd
  intro q hq hd hqpr
  have hl : p ≤ q := by
    rcases hq.dvd_mul.mp hqpr with d|d
    · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)).symm.le
    · exact (ha q hq d).le
  have hu := Nat.le_of_dvd (Nat.succ_pos _) hd
  rcases (show q = p ∨ q = p+1 by omega) with rfl|rfl
  · exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr hd)
  · have h2 := (hp.odd_of_ne_two h.ne').add_odd odd_one
    exact (show 2 ≠ p+1 by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2.two_dvd)

theorem cancel_due (hm : 0 < m) (h : D*t ∣ m^2*r^2) :
    due m D * t ∣ spare m D * r^2 := by
  have hg := Nat.gcd_pos_of_pos_left D (pow_pos hm 2)
  apply Nat.dvd_of_mul_dvd_mul_left hg
  unfold due spare
  rw [← mul_assoc,← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact h

theorem available (hm : 0 < m) (h : D*t ∣ m^2*r^2) (co : t.Coprime r) :
    t ∣ spare m D :=
  (co.pow_right 2).dvd_of_dvd_mul_right ((dvd_mul_left _ _).trans (cancel_due hm h))

theorem forced (hm : 0 < m) (h : D*t ∣ m^2*r^2) (ha : Above b r) :
    Above b (due m D) := by
  have hc : (spare m D).Coprime (due m D) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left D (pow_pos hm 2))
  have hd := hc.symm.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans (cancel_due hm h))
  exact fun q hq hq' => ha q hq (hq.dvd_of_dvd_pow (hq'.trans hd))

end
end Square
