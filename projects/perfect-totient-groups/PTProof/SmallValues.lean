module

public import PTProof.Chain

@[expose] public section

namespace PT

theorem tot_8019 : Nat.totient 8019 = 4860 := by
  rw [show 8019 = 3^6 * 11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (3^6) (11)),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 6),
    Nat.totient_prime (by decide : Nat.Prime 11)]
  decide

theorem tot_5940 : Nat.totient 5940 = 1440 := by
  rw [show 5940 = 2^2 * 3^3 * 5 * 11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^2 * 3^3 * 5) (11)),
    Nat.totient_mul (by decide : Nat.Coprime (2^2 * 3^3) (5)),
    Nat.totient_mul (by decide : Nat.Coprime (2^2) (3^3)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 2),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 3),
    Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 11)]
  decide

theorem tot_1440 : Nat.totient 1440 = 384 := by
  rw [show 1440 = 2^5 * 3^2 * 5 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^5 * 3^2) (5)),
    Nat.totient_mul (by decide : Nat.Coprime (2^5) (3^2)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 5),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2),
    Nat.totient_prime (by decide : Nat.Prime 5)]
  decide

theorem tot_384 : Nat.totient 384 = 128 := by
  rw [show 384 = 2^7 * 3 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^7) (3)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 7),
    Nat.totient_prime (by decide : Nat.Prime 3)]
  decide

theorem tot_4860 : Nat.totient 4860 = 1296 := by
  rw [show 4860 = 2^2 * 3^5 * 5 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^2 * 3^5) (5)),
    Nat.totient_mul (by decide : Nat.Coprime (2^2) (3^5)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 2),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 5),
    Nat.totient_prime (by decide : Nat.Prime 5)]
  decide

theorem tot_1296 : Nat.totient 1296 = 432 := by
  rw [show 1296 = 2^4 * 3^4 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^4) (3^4)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 4)]
  decide

theorem tot_432 : Nat.totient 432 = 144 := by
  rw [show 432 = 2^4 * 3^3 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^4) (3^3)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 3)]
  decide

theorem tot_144 : Nat.totient 144 = 48 := by
  rw [show 144 = 2^4 * 3^2 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^4) (3^2)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2)]
  decide

theorem tot_48 : Nat.totient 48 = 16 := by
  rw [show 48 = 2^4 * 3 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^4) (3)),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4),
    Nat.totient_prime (by decide : Nat.Prime 3)]
  decide

theorem small_group_total : Total 5940 8019 := by
  have h₁ := total_step (by decide) tot_384 (total_two_pow 7)
  have h₂ := total_step (by decide) tot_1440 h₁
  exact total_step (by decide) tot_5940 h₂

theorem small_number_total : Total (Nat.totient 8019) 6811 := by
  rw [tot_8019]
  have h₁ := total_step (by decide) tot_48 (total_two_pow 4)
  have h₂ := total_step (by decide) tot_144 h₁
  have h₃ := total_step (by decide) tot_432 h₂
  have h₄ := total_step (by decide) tot_1296 h₃
  exact total_step (by decide) tot_4860 h₄

end PT
