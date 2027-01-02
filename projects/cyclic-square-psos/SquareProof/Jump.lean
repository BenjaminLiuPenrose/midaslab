module
public import SquareProof.Small

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


set_option maxHeartbeats 1000000 in
theorem jump {a r : ℕ} (hg : Good (2^a*r)) (ho : ¬ 2 ∣ r) (ha : 4 ≤ a) :
    256 ≤ a := by
  have f2 := five hg ((pow_dvd_pow 2 (by omega : 3 ≤ a)).trans (dvd_mul_right _ _))
  have f3 := f2.push (a:=4) (p:=31) (c:=5) hg
    ((pow_dvd_pow 2 (by omega : 4 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b3 : 11 ≤ 2*a := f3.bound hg ho
  have f4 := f3.push (a:=6) (p:=127) (c:=7) hg
    ((pow_dvd_pow 2 (by omega : 6 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b4 : 18 ≤ 2*a := f4.bound hg ho
  have f5 := f4.push (a:=9) (p:=11) (c:=2) hg
    ((pow_dvd_pow 2 (by omega : 9 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b5 : 20 ≤ 2*a := f5.bound hg ho
  have f6 := f5.push (a:=10) (p:=23) (c:=3) hg
    ((pow_dvd_pow 2 (by omega : 10 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b6 : 23 ≤ 2*a := f6.bound hg ho
  have f7 := f6.push (a:=12) (p:=8191) (c:=13) hg
    ((pow_dvd_pow 2 (by omega : 12 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 13) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b7 : 36 ≤ 2*a := f7.bound hg ho
  have f8 := f7.push (a:=16) (p:=131071) (c:=17) hg
    ((pow_dvd_pow 2 (by omega : 16 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 17) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b8 : 53 ≤ 2*a := f8.bound hg ho
  have f9 := f8.push (a:=18) (p:=524287) (c:=19) hg
    ((pow_dvd_pow 2 (by omega : 18 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 19) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b9 : 72 ≤ 2*a := f9.bound hg ho
  have f10 := f9.push (a:=22) (p:=47) (c:=4) hg
    ((pow_dvd_pow 2 (by omega : 22 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b10 : 76 ≤ 2*a := f10.bound hg ho
  have f11 := f10.push (a:=30) (p:=2147483647) (c:=31) hg
    ((pow_dvd_pow 2 (by omega : 30 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 31) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b11 : 107 ≤ 2*a := f11.bound hg ho
  have f12 := f11.push (a:=36) (p:=223) (c:=5) hg
    ((pow_dvd_pow 2 (by omega : 36 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b12 : 112 ≤ 2*a := f12.bound hg ho
  have f13 := f12.push (a:=38) (p:=79) (c:=4) hg
    ((pow_dvd_pow 2 (by omega : 38 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b13 : 116 ≤ 2*a := f13.bound hg ho
  have f14 := f13.push (a:=42) (p:=431) (c:=4) hg
    ((pow_dvd_pow 2 (by omega : 42 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b14 : 120 ≤ 2*a := f14.bound hg ho
  have f15 := f14.push (a:=60) (p:=2305843009213693951) (c:=61) hg
    ((pow_dvd_pow 2 (by omega : 60 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 61) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b15 : 181 ≤ 2*a := f15.bound hg ho
  have f16 := f15.push (a:=88) (p:=618970019642690137449562111) (c:=89) hg
    ((pow_dvd_pow 2 (by omega : 88 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 89) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b16 : 270 ≤ 2*a := f16.bound hg ho
  have f17 := f16.push (a:=106) (p:=162259276829213363391578010288127) (c:=107) hg
    ((pow_dvd_pow 2 (by omega : 106 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 107) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b17 : 377 ≤ 2*a := f17.bound hg ho
  have f18 := f17.push (a:=126) (p:=170141183460469231731687303715884105727) (c:=127) hg
    ((pow_dvd_pow 2 (by omega : 126 ≤ a)).trans (dvd_mul_right _ _))
    (show Nat.Prime (mersenne 127) by apply lucas_lehmer_sufficiency <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b18 : 504 ≤ 2*a := f18.bound hg ho
  have f19 := f18.push (a:=190) (p:=383) (c:=7) hg
    ((pow_dvd_pow 2 (by omega : 190 ≤ a)).trans (dvd_mul_right _ _))
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b19 : 511 ≤ 2*a := f19.bound hg ho
  omega

end
end Square
