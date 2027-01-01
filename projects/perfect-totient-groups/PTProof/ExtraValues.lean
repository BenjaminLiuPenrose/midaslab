module

public import PTProof.Chain

@[expose] public section

/-! Euler totients for the nonabelian example and its order. -/

namespace PT

theorem tot_3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
theorem tot_7 : Nat.totient 7 = 6 := Nat.totient_prime (by decide : Nat.Prime 7)
theorem tot_19 : Nat.totient 19 = 18 := Nat.totient_prime (by decide : Nat.Prime 19)

theorem tot_21 : Nat.totient 21 = 12 := by
  rw [show 21 = 3*7 by decide, Nat.totient_mul (by decide : Nat.Coprime 3 7), tot_3, tot_7]

theorem tot_57 : Nat.totient 57 = 36 := by
  rw [show 57 = 3*19 by decide, Nat.totient_mul (by decide : Nat.Coprime 3 19), tot_3, tot_19]

theorem tot_133 : Nat.totient 133 = 108 := by
  rw [show 133 = 7*19 by decide, Nat.totient_mul (by decide : Nat.Coprime 7 19), tot_7, tot_19]

theorem tot_399 : Nat.totient 399 = 216 := by
  rw [show 399 = 3*133 by decide, Nat.totient_mul (by decide : Nat.Coprime 3 133), tot_3, tot_133]

theorem phi_lcm_1 : Nat.totient 399 = 216 := tot_399
theorem phi_lcm_3 : Nat.totient 133 = 108 := tot_133
theorem phi_lcm_19 : Nat.totient 21 = 12 := tot_21

private theorem tot_23 (a b : ℕ) :
    Nat.totient (2^(a+1) * 3^(b+1)) = 2^(a+1) * 3^b := by
  rw [Nat.totient_mul ((by decide : Nat.Coprime 2 3).pow (a+1) (b+1)),
    Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime_pow_succ Nat.prime_three]
  ring

private theorem tot_16632 : Nat.totient 16632 = 4320 := by
  rw [show 16632 = 2^(2+1)*3^(2+1)*7*11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^(2+1)*3^(2+1)*7) 11),
    Nat.totient_mul (by decide : Nat.Coprime (2^(2+1)*3^(2+1)) 7),
    tot_23, tot_7, Nat.totient_prime (by decide : Nat.Prime 11)]
  decide

private theorem tot_4320 : Nat.totient 4320 = 1152 := by
  rw [show 4320 = 2^(4+1)*3^(2+1)*5 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^(4+1)*3^(2+1)) 5),
    tot_23, Nat.totient_prime (by decide : Nat.Prime 5)]
  decide

theorem nonab_total : Total 16632 22743 := by
  have h1 : Total 384 639 := total_step (by decide : 1 < 384) (tot_23 6 0) (total_two_pow 7)
  have h2 : Total 1152 1791 := total_step (by decide : 1 < 1152) (tot_23 6 1) h1
  have h3 := total_step (by decide : 1 < 4320) tot_4320 h2
  exact total_step (by decide : 1 < 16632) tot_16632 h3

theorem tot_22743 : Nat.totient 22743 = 12312 := by
  rw [show 22743 = 3^2*7*19^2 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (3^2*7) (19^2)),
    Nat.totient_mul (by decide : Nat.Coprime (3^2) 7),
    Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 2), tot_7,
    Nat.totient_prime_pow (by decide : Nat.Prime 19) (by decide : 0 < 2)]
  decide

private theorem tot_12312 : Nat.totient 12312 = 3888 := by
  rw [show 12312 = 2^(2+1)*3^(3+1)*19 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^(2+1)*3^(3+1)) 19), tot_23, tot_19]
  decide

theorem nonab_number : Total (Nat.totient 22743) 18151 := by
  rw [tot_22743]
  have h1 := total_step (by decide : 1 < 48) (tot_23 3 0) (total_two_pow 4)
  have h2 := total_step (by decide : 1 < 144) (tot_23 3 1) h1
  have h3 := total_step (by decide : 1 < 432) (tot_23 3 2) h2
  have h4 := total_step (by decide : 1 < 1296) (tot_23 3 3) h3
  have h5 := total_step (by decide : 1 < 3888) (tot_23 3 4) h4
  exact total_step (by decide : 1 < 12312) tot_12312 h5

end PT
