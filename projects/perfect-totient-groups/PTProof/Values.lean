module

public import PTProof.Base

@[expose] public section

/-! The non-power-of-two steps in the two totient chains. -/

namespace PT

theorem tot_38855 : Nat.totient 38855 = 29376 := by
  rw [show 38855 = 5 * 19 * 409 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (5 * 19) 409),
    Nat.totient_mul (by decide : Nat.Coprime 5 19),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 19),
    Nat.totient_prime (by norm_num : Nat.Prime 409)]

theorem tot_349695 : Nat.totient 349695 = 176256 := by
  rw [show 349695 = 3^2 * 38855 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (3^2) 38855),
    Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 2), tot_38855]
  decide

private theorem tot_two_three (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.totient (2^a * 3^b) = 2^(a-1) * (3^(b-1) * 2) := by
  rw [Nat.totient_mul ((by decide : Nat.Coprime 2 3).pow a b),
    Nat.totient_prime_pow Nat.prime_two ha, Nat.totient_prime_pow Nat.prime_three hb]
  simp

private theorem tot_two_three_seventeen (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.totient (2^a * 3^b * 17) = 2^(a-1) * (3^(b-1) * 2) * 16 := by
  have hc : Nat.Coprime (2^a * 3^b) 17 :=
    ((by decide : Nat.Coprime 2 17).pow_left a).mul_left
      ((by decide : Nat.Coprime 3 17).pow_left b)
  rw [Nat.totient_mul hc, tot_two_three a b ha hb, Nat.totient_prime (by decide : Nat.Prime 17)]

theorem tot_235008 : Nat.totient 235008 = 73728 := by
  rw [show 235008 = 2^9 * 3^3 * 17 by decide, tot_two_three_seventeen 9 3 (by decide) (by decide)]
  decide

theorem tot_73728 : Nat.totient 73728 = 24576 := by
  rw [show 73728 = 2^13 * 3^2 by decide, tot_two_three 13 2 (by decide) (by decide)]
  decide

theorem tot_24576 : Nat.totient 24576 = 8192 := by
  rw [show 24576 = 2^13 * 3^1 by decide, tot_two_three 13 1 (by decide) (by decide)]
  decide

theorem tot_176256 : Nat.totient 176256 = 55296 := by
  rw [show 176256 = 2^7 * 3^4 * 17 by decide, tot_two_three_seventeen 7 4 (by decide) (by decide)]
  decide

theorem tot_55296 : Nat.totient 55296 = 18432 := by
  rw [show 55296 = 2^11 * 3^3 by decide, tot_two_three 11 3 (by decide) (by decide)]
  decide

theorem tot_18432 : Nat.totient 18432 = 6144 := by
  rw [show 18432 = 2^11 * 3^2 by decide, tot_two_three 11 2 (by decide) (by decide)]
  decide

theorem tot_6144 : Nat.totient 6144 = 2048 := by
  rw [show 6144 = 2^11 * 3^1 by decide, tot_two_three 11 1 (by decide) (by decide)]
  decide

end PT
