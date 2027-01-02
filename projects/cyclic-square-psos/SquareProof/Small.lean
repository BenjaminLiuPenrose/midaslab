module
public import SquareProof.Force

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


variable {a n r : ℕ}

theorem three (hg : Good n) (ha : 2^1 ∣ n) : Packet n 3 2 :=
  (start n).push (p:=3) (c:=2) hg ha Nat.prime_three (by decide) (by decide) (by decide)

theorem seven (hg : Good n) (ha : 2^2 ∣ n) : Packet n 21 5 :=
  (three hg ((pow_dvd_pow 2 (by decide : 1 ≤ 2)).trans ha)).push (p:=7) (c:=3) hg ha
    (by decide) (by decide) (by decide) (by decide)

theorem five (hg : Good n) (ha : 2^3 ∣ n) : Packet n 105 6 :=
  (seven hg ((pow_dvd_pow 2 (by decide : 2 ≤ 3)).trans ha)).push (p:=5) (c:=1) hg ha
    (by decide) (by decide) (by decide) (by decide)

theorem tiny (hg : Good (2^a*r)) (hr : 0 < r) (ho : ¬ 2 ∣ r) (ha : a ≤ 3) :
    2^a*r = 1 ∨ 2^a*r = 6 ∨ 2^a*r = 840 := by
  interval_cases a
  · left
    have he := (start _).exact_odd (d:=1) hg ho (by decide) hr fun p hp hd =>
      (hp.not_dvd_one hd).elim
    rw [he];rfl
  · right;left
    have he := (three hg (dvd_mul_right _ _)).exact_odd hg ho (by decide) hr (by
      intro p hp hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
      subst p
      exact ⟨13,by decide,by decide,by decide,by decide⟩)
    rw [he];rfl
  · have := (seven hg (dvd_mul_right _ _)).bound hg ho
    omega
  · right;right
    have he := (five hg (dvd_mul_right _ _)).exact_odd hg ho (by decide) hr (by
      intro p hp hd
      change p ∣ 3*(5*7) at hd
      rcases hp.dvd_mul.mp hd with h|h
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
        subst p
        exact ⟨13,by decide,by decide,by decide,by decide⟩
      rcases hp.dvd_mul.mp h with h|h
      · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
        subst p
        exact ⟨31,by decide,by decide,by decide,by decide⟩
      · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
        subst p
        exact ⟨19,by decide,by decide,by decide,by decide⟩)
    rw [he];rfl

theorem units : Good 1 := by
  intro d hd
  rw [Nat.eq_one_of_dvd_one hd]
  simp

theorem six : Good 6 := by
  rw [good_iff (by decide),show 6 = 2^1*3^1 by decide,
    L_mul (by decide) (by decide) (by decide),L_pow Nat.prime_two,L_pow Nat.prime_three]
  decide

theorem eightForty : Good 840 := by
  rw [good_iff (by decide),show 840 = 2^3*(3^1*(5^1*7^1)) by decide,
    L_mul (by decide) (by decide) (by decide),L_pow Nat.prime_two,
    L_mul (by decide) (by decide) (by decide),L_pow Nat.prime_three,
    L_mul (by decide) (by decide) (by decide),
    L_pow (by decide : Nat.Prime 5),L_pow (by decide : Nat.Prime 7)]
  decide

end
end Square
