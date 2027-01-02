module
public import CyclicityProof.Low
open SemidirectProduct Subgroup ArithmeticFunction Multiplicative
namespace CycReal

public abbrev C (n : ℕ) := Multiplicative (ZMod n)

public theorem card_C (n : ℕ) [NeZero n] : Nat.card (C n) = n := by
  rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod n)), Nat.card_eq_fintype_card, ZMod.card]

public theorem realize_action {m p k : ℕ} [NeZero m]
    (hp : p.Prime) (co : m.Coprime p) (u : MulAut (C m))
    (ord : orderOf u = p) (free : ∀ x, u x = x → x = 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = m*p^(k+1) ∧
      Nat.card (Subgroup G) = (k+1)*sigma 0 m+sigma 1 m ∧
      cyc G = (k+1)*sigma 0 m+m := by
  let n := p^(k+1)
  have hn : 1 < n := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
  have : Fact (1 < n) := ⟨hn⟩
  have : NeZero n := ⟨by omega⟩
  have un : u^n = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
    rw [ord]; exact dvd_pow_self _ (by omega : k+1 ≠ 0))
  let g : C n := ofAdd 1
  let f : C n →* MulAut (C m) :=
    { toFun := fun x => u^x.toAdd.val
      map_one' := by change u^(0 : ZMod n).val = 1; simp
      map_mul' := by
        intro x y
        change u^(x.toAdd+y.toAdd).val = u^x.toAdd.val*u^y.toAdd.val
        rw [ZMod.val_add, ← pow_add]
        exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) un }
  have fg : f g = u := by
    change u^(1 : ZMod n).val = u
    rw [ZMod.val_one,pow_one]
  have gen : zpowers g = ⊤ := by
    apply top_unique
    intro x _
    have h : g ^ x.toAdd.val = x := by
      apply Multiplicative.toAdd.injective
      change x.toAdd.val • (1 : ZMod n) = x.toAdd
      rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    exact h ▸ (zpowers g).pow_mem (mem_zpowers g) x.toAdd.val
  have fi : Finite (C m ⋊[f] C n) := Finite.of_equiv (C m × C n) equivProd.symm
  refine ⟨C m ⋊[f] C n,inferInstance,fi,?_,?_⟩
  · rw [SemidirectProduct.card,card_C,card_C]
  · have t := semi_counts (f := f) (k := k) hp (card_C n)
      (by rwa [card_C]) gen (fg.symm ▸ ord) (by rwa [fg])
    rwa [card_C] at t

public theorem inversion {m a : ℕ} (hm : 1 < m) (ha : 0 < a) (co : m.Coprime 2) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = m*2^a ∧ Nat.card (Subgroup G) = a*sigma 0 m+sigma 1 m ∧
      cyc G = a*sigma 0 m+m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have : NeZero m := ⟨by omega⟩
  let u : MulAut (C m) := MulEquiv.inv _
  have free (x : C m) (h : u x = x) : x = 1 := by
    have d : orderOf x ∣ 2 := by
      apply orderOf_dvd_iff_pow_eq_one.mpr
      rw [sq]
      exact inv_eq_iff_mul_eq_one.mp h
    have t := _root_.orderOf_dvd_natCard x
    rw [card_C] at t
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd t d))
  apply realize_action Nat.prime_two co u _ free
  apply orderOf_eq_prime
  · ext x
    change ((x : C m)⁻¹)⁻¹ = x
    rw [inv_inv]
  · intro e
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C m)
    rw [card_C] at hx
    have one := free x (by rw [e]; rfl)
    rw [one,orderOf_one] at hx
    omega

public theorem auxiliary {b : ℕ} (hb : 0 < b) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 7*3^b ∧ Nat.card (Subgroup G) = 2*b+8 ∧ cyc G = 2*b+7 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have seven (x : C 7) : x^7 = 1 := by
    have h := pow_card_eq_one' (x := x)
    rwa [card_C] at h
  let u : MulAut (C 7) :=
    { toFun := fun x => x^2
      invFun := fun x => x^4
      left_inv := by
        intro x
        change (x^2)^4 = x
        rw [← pow_mul,show 2*4=7+1 by decide,pow_succ,
          seven,one_mul]
      right_inv := by
        intro x
        change (x^4)^2 = x
        rw [← pow_mul,show 4*2=7+1 by decide,pow_succ,
          seven,one_mul]
      map_mul' := fun x y => mul_pow x y 2 }
  have free (x : C 7) (h : u x = x) : x = 1 := by
    change x^2 = x at h
    rw [sq] at h
    exact mul_left_cancel (h.trans (mul_one x).symm)
  have ord : orderOf u = 3 := by
    apply orderOf_eq_prime
    · ext x
      change ((x^2)^2)^2 = (x : C 7)
      rw [← pow_mul, ← pow_mul, show 2*2*2=7+1 by decide, pow_succ,
        seven,one_mul]
    · intro e
      have bad := free (ofAdd 1) (by rw [e]; rfl)
      exact (by decide : (1 : ZMod 7) ≠ 0) (congrArg Multiplicative.toAdd bad)
  have e := realize_action (k := k) Nat.prime_three (by decide : Nat.Coprime 7 3) u ord free
  have h0 : sigma 0 7 = 2 := by rw [sigma_zero_apply]; decide
  have h1 : sigma 1 7 = 8 := by rw [sigma_one_apply]; decide
  rwa [h0,h1,mul_comm (k+1) 2] at e

end CycReal
