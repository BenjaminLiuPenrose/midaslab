module
public import ExponentProof.Defs
public import Mathlib.GroupTheory.Exponent

@[expose] public section
namespace ExpClasses
open Subgroup Monoid

variable {G : Type*} [Group G] {a b c : ℕ}

theorem Link.dvd (h : Link G a b) : a ∣ b := by
  obtain ⟨A,B,le,rfl,rfl⟩ := h
  exact exponent_dvd_of_monoidHom (inclusion le) (inclusion_injective le)

theorem Value.refl (h : Value G a) : Link G a a := by
  obtain ⟨A,rfl⟩ := h
  exact ⟨A,A,le_rfl,rfl,rfl⟩

theorem Link.antisymm (h : Link G a b) (h' : Link G b a) : a = b :=
  Nat.dvd_antisymm h.dvd h'.dvd

theorem Link.left (h : Link G a b) : Value G a := by
  obtain ⟨A,B,_,ha,_⟩ := h
  exact ⟨A,ha⟩

theorem Link.right (h : Link G a b) : Value G b := by
  obtain ⟨A,B,_,_,hb⟩ := h
  exact ⟨B,hb⟩

theorem cyclic_exp (x : G) : exponent (zpowers x) = orderOf x := by
  apply Nat.dvd_antisymm
  · rw [exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨y,hy⟩
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hy
    apply Subtype.ext
    change (x ^ k) ^ orderOf x = 1
    rw [← zpow_natCast,← zpow_mul, mul_comm,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow]
  · have h := order_dvd_exponent (⟨x,mem_zpowers x⟩ : zpowers x)
    rwa [Subgroup.orderOf_mk] at h

variable [Finite G]

theorem Value.pos (h : Value G a) : 0 < a := by
  obtain ⟨H,rfl⟩ := h
  exact Nat.pos_of_ne_zero exponent_ne_zero_of_finite

theorem prime_link (h : Value G b) {p k : ℕ} (hp : p.Prime) (d : p^k ∣ b) :
    Link G (p^k) b := by
  obtain ⟨H,rfl⟩ := h
  obtain ⟨⟨x,hx⟩,ox⟩ := hp.exists_orderOf_eq_pow_factorization_exponent H
  rw [Subgroup.orderOf_mk] at ox
  have dv : p^k ∣ orderOf x := by
    rw [ox]
    exact pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization exponent_ne_zero_of_finite).mp d)
  let y := x^(orderOf x/p^k)
  exact ⟨zpowers y,H,zpowers_le.mpr (H.pow_mem hx _),
    (cyclic_exp y).trans (orderOf_pow_orderOf_div (orderOf_pos _).ne' dv),rfl⟩

end ExpClasses
