module
public import ExponentProof.Five
public import ExponentProof.Links

@[expose] public section
namespace Sharp
open Equiv Equiv.Perm Subgroup Monoid

def r : A := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4, by
  rw [mem_alternatingGroup]
  simp only [map_mul,sign_swap (by decide : (0:I) ≠ 1), sign_swap (by decide : (1:I) ≠ 2),
    sign_swap (by decide : (2:I) ≠ 3), sign_swap (by decide : (3:I) ≠ 4)]
  decide⟩
def t : A := ⟨swap 1 4 * swap 2 3, mul_mem_alternatingGroup_of_isSwap
  ⟨_,_,by decide,rfl⟩ ⟨_,_,by decide,rfl⟩⟩
def q : A := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5, by
  rw [mem_alternatingGroup]
  simp only [map_mul,sign_swap (by decide : (0:I) ≠ 1), sign_swap (by decide : (1:I) ≠ 2),
    sign_swap (by decide : (2:I) ≠ 3), sign_swap (by decide : (4:I) ≠ 5)]
  decide⟩

theorem ordR : orderOf r = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Subtype.ext; apply Perm.ext; intro i; fin_cases i <;> rfl
  intro e
  have h := congrArg (fun g : A => (g : Perm I) 0) e
  exact (by decide : (1:I) ≠ 0) h

theorem ordT : orderOf t = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext; apply Perm.ext; intro i; fin_cases i <;> rfl
  intro e
  have h := congrArg (fun g : A => (g : Perm I) 1) e
  exact (by decide : (4:I) ≠ 1) h

theorem ordQ : orderOf q = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro e
    have h := congrArg (fun g : A => (g : Perm I) 0) e
    exact (by decide : (2:I) ≠ 0) h
  apply Subtype.ext; apply Perm.ext; intro i; fin_cases i <;> rfl

theorem expA : exponent A = 60 := by
  apply Nat.dvd_antisymm upperA
  have h4 : 4 ∣ exponent A := ordQ ▸ order_dvd_exponent q
  have h5 : 5 ∣ exponent A := ordR ▸ order_dvd_exponent r
  have h3 := prime_exp 3 (G := A) (by rw [cardA]; decide)
  omega

theorem flip (n : ℤ) : t * r^n = r^(-n) * t := by
  have h : SemiconjBy t r r⁻¹ := by
    apply Subtype.ext; apply Perm.ext; intro i; fin_cases i <;> rfl
  rw [zpow_neg, ← inv_zpow]
  exact h.zpow_right n

theorem tt : t * t = 1 := by rw [← sq, ← ordT, pow_orderOf_eq_one]

theorem reflSq (n : ℤ) : (r^n*t)^2 = 1 := by
  rw [sq,mul_assoc,← mul_assoc t,flip,mul_assoc _ t,tt,mul_one,← zpow_add]
  simp

def D : Subgroup A where
  carrier := {x | ∃ n : ℤ, x = r^n ∨ x = r^n*t}
  one_mem' := ⟨0, Or.inl (zpow_zero _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨n,rfl|rfl⟩ ⟨m,rfl|rfl⟩
    · exact ⟨n+m, Or.inl (zpow_add ..).symm⟩
    · exact ⟨n+m, Or.inr (by rw [zpow_add,mul_assoc])⟩
    · exact ⟨n+ -m, Or.inr (by rw [zpow_add,mul_assoc,flip,mul_assoc])⟩
    · exact ⟨n+ -m, Or.inl (by rw [zpow_add,mul_assoc,← mul_assoc t,flip,mul_assoc _ t,tt,mul_one])⟩
  inv_mem' := by
    rintro _ ⟨n,rfl|rfl⟩
    · exact ⟨-n,Or.inl (zpow_neg ..).symm⟩
    · exact ⟨n, Or.inr (inv_eq_of_mul_eq_one_right (by rw [← sq,reflSq]))⟩

theorem rd : zpowers r ≤ D := zpowers_le.mpr ⟨1,Or.inl (zpow_one _).symm⟩

theorem expD : exponent D = 10 := by
  apply Nat.dvd_antisymm
  · rw [exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨x,n,h⟩
    apply Subtype.ext
    change x^10 = 1
    rcases h with rfl|rfl
    · rw [← zpow_natCast, ← zpow_mul, mul_comm,zpow_mul,zpow_natCast,
        show r^10 = 1 from orderOf_dvd_iff_pow_eq_one.mp (by rw [ordR]; decide),one_zpow]
    · rw [show 10 = 2 * 5 by decide, pow_mul, reflSq,one_pow]
  have h5 := order_dvd_exponent (⟨r, rd (mem_zpowers _)⟩ : D)
  have tm : t ∈ D := ⟨0, Or.inr (by simp)⟩
  have h2 := order_dvd_exponent (⟨t, tm⟩ : D)
  rw [Subgroup.orderOf_mk,ordR] at h5
  rw [Subgroup.orderOf_mk,ordT] at h2
  omega

end Sharp
