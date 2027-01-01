module

public import CsdProof.Setup

@[expose] public section

/-!
# Subgroups under doubling and reduction

Doubling the first coordinate identifies the smaller group with the kernel
of parity in the larger group. In the opposite direction the kernel of
reduction is contained in every subgroup meeting the odd coset.
-/

namespace Csd.Family.Layer

open Multiplicative

abbrev m (n : ℕ) := 2 ^ (n+2)

theorem twice (n : ℕ) : m (n+1) = 2 * m n := pow_succ' 2 (n+2)
theorem divides (n : ℕ) : m n ∣ m (n+1) := by rw [twice]; exact dvd_mul_left _ _
theorem even (n : ℕ) : 2 ∣ m n := dvd_pow_self _ (by omega : n+2 ≠ 0)

def up (n : ℕ) : V n →* V (n+1) :=
  MonoidHom.mk' (fun x => ofAdd (↑(2 * x.toAdd.1.val), x.toAdd.2)) (by
    intro x y
    apply Multiplicative.ext
    refine Prod.ext ?_ rfl
    change (↑(2 * (x.toAdd.1 + y.toAdd.1).val) : ZMod (m (n+1))) =
      ↑(2 * x.toAdd.1.val) + ↑(2 * y.toAdd.1.val)
    apply ZMod.val_injective
    rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_add,
      ← Nat.mul_add, twice, Nat.mul_mod_mul_left, Nat.mod_mod, Nat.mul_mod_mul_left])

def down (n : ℕ) : V (n+1) →* V n :=
  AddMonoidHom.toMultiplicative
    ((ZMod.castHom (divides n) (ZMod (m n))).toAddMonoidHom.prodMap
      (AddMonoidHom.id (ZMod 4 × ZMod 2)))

variable {n : ℕ}

theorem up_val (x : V n) : ((up n) x).toAdd.1.val = 2 * x.toAdd.1.val := by
  change (↑(2 * x.toAdd.1.val) : ZMod (m (n+1))).val = _
  apply ZMod.val_natCast_of_lt
  rw [twice]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by decide)

theorem up_tail (x : V n) : ((up n) x).toAdd.2 = x.toAdd.2 := rfl

theorem up_inj (n : ℕ) : Function.Injective (up n) := by
  intro x y he
  have hv := congrArg (fun z : V (n+1) => z.toAdd.1.val) he
  rw [up_val, up_val] at hv
  apply Multiplicative.ext
  refine Prod.ext (ZMod.val_injective _ (by omega)) ?_
  exact congrArg (fun z : V (n+1) => z.toAdd.2) he

theorem range_up (y : V (n+1)) : y ∈ (up n).range ↔ ¬ odd y := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    unfold odd
    rw [up_val]
    omega
  · intro hy
    unfold odd at hy
    have hlt : y.toAdd.1.val < 2 * m n := (ZMod.val_lt _).trans_eq (twice n)
    have hd : y.toAdd.1.val / 2 < m n := by omega
    let x : V n := ofAdd (↑(y.toAdd.1.val / 2), y.toAdd.2)
    refine ⟨x, Multiplicative.ext (Prod.ext (ZMod.val_injective _ ?_) rfl)⟩
    rw [up_val]
    change 2 * (↑(y.toAdd.1.val / 2) : ZMod (m n)).val = _
    rw [ZMod.val_natCast_of_lt hd]
    omega

theorem down_surj (n : ℕ) : Function.Surjective (down n) := by
  intro y
  obtain ⟨t, ht⟩ := ZMod.castHom_surjective (divides n) y.toAdd.1
  exact ⟨ofAdd (t,y.toAdd.2), Multiplicative.ext (Prod.ext ht rfl)⟩

theorem down_val (y : V (n+1)) :
    ((down n) y).toAdd.1.val = y.toAdd.1.val % m n := by
  change (ZMod.castHom (divides n) (ZMod (m n)) y.toAdd.1).val = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

theorem odd_down (y : V (n+1)) : odd (down n y) ↔ odd y := by
  unfold odd
  rw [down_val, Nat.mod_mod_of_dvd _ (even n)]

theorem half_power {x : V (n+1)} (hx : odd x) :
    (x ^ m n).toAdd.1.val = m n ∧ (x ^ m n).toAdd.2 = 0 := by
  have hlt : m n < m (n+1) := by
    have hp : 0 < m n := by unfold m; positivity
    rw [twice]
    omega
  rw [toAdd_pow, show x.toAdd = (x.toAdd.1,x.toAdd.2.1,x.toAdd.2.2) from rfl,
    Prod.smul_mk, Prod.smul_mk]
  constructor
  · change (m n • x.toAdd.1).val = m n
    rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast_of_lt hlt]
    have hmod : m (n+1) = m n * 2 := pow_succ 2 (n+2)
    unfold odd at hx
    change m n * x.toAdd.1.val % m (n+1) = _
    rw [hmod, Nat.mul_mod_mul_left, hx, mul_one]
  · have h4 : (↑(m n) : ZMod 4) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 (by omega : 2 ≤ n + 2))
    have h2 : (↑(m n) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (even n)
    change (m n • x.toAdd.2.1, m n • x.toAdd.2.2) = (0,0)
    simp only [nsmul_eq_mul, h4, h2, zero_mul]

theorem kernel_inside {B : Subgroup (V (n+1))} (hB : active B) :
    (down n).ker ≤ B := by
  obtain ⟨x,hx,ho⟩ := hB
  intro y hy
  have he := MonoidHom.mem_ker.mp hy
  have hm := down_val y
  rw [he] at hm
  have hz : 0 = y.toAdd.1.val % m n := by simpa using hm
  have ht : y.toAdd.2 = 0 := congrArg (fun z : V n => z.toAdd.2) he
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz.symm
  have hl : y.toAdd.1.val < m n * 2 := (ZMod.val_lt _).trans_eq (pow_succ 2 (n+2))
  rw [hk] at hl
  have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hl
  interval_cases k
  · have hy1 : y = 1 := by
      refine Multiplicative.ext (Prod.ext (ZMod.val_injective _ ?_) ht)
      rw [hk, mul_zero]
      simp
    exact hy1.symm ▸ B.one_mem
  · have hy2 : y = x ^ m n := by
      refine Multiplicative.ext (Prod.ext (ZMod.val_injective _ ?_) (ht.trans (half_power ho).2.symm))
      rw [hk, mul_one, (half_power ho).1]
    exact hy2.symm ▸ B.pow_mem hx (m n)

end Csd.Family.Layer
