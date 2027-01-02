module
public import Mathlib
open Subgroup
open scoped commutatorElement
namespace IntegralTest
variable {G : Type*} [Group G]

private theorem flip {x y : G} (hx : x⁻¹ = x) (hy : y⁻¹ = y) :
    MulAut.conj x ⁅x,y⁆ = ⁅x,y⁆⁻¹ := by
  rw [MulAut.conj_apply, commutatorElement_inv, commutatorElement_def, commutatorElement_def]
  have xx : x * x = 1 := inv_eq_iff_mul_eq_one.mp hx
  simp only [hx,hy,← mul_assoc, xx, one_mul]

public theorem pair_derived {x y : G} (hx : x⁻¹ = x) (hy : y⁻¹ = y) :
    ⁅Subgroup.closure ({x,y} : Set G), Subgroup.closure ({x,y} : Set G)⁆ =
      zpowers ⁅x,y⁆ := by
  let s : Set G := {x,y}
  let C := zpowers ⁅x,y⁆
  have inv (a : G) (ha : a ∈ s) : a⁻¹ = a := by
    rcases (show a = x ∨ a = y from ha) with rfl|rfl
    · exact hx
    · exact hy
  have act (a : G) (ha : a ∈ s) : MulAut.conj a ⁅x,y⁆ = ⁅x,y⁆⁻¹ := by
    rcases (show a = x ∨ a = y from ha) with rfl|rfl
    · exact flip hx hy
    · have e := flip hy hx
      rw [← commutatorElement_inv, map_inv, inv_inv] at e
      exact inv_eq_iff_eq_inv.mp e
  have extend (z : G) (h : ∀ a ∈ s, ⁅a,z⁆ ∈ C) :
      ∀ a ∈ Subgroup.closure s, ⁅a,z⁆ ∈ C := by
    have step (a : G) (ha : a ∈ s) (b : G) (hb : ⁅b,z⁆ ∈ C) : ⁅a*b,z⁆ ∈ C := by
      rw [commutatorElement_mul_left_eq_conj_mul]
      refine C.mul_mem ?_ (h a ha)
      change MulAut.conj a ⁅b,z⁆ ∈ C
      obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hb
      rw [← hk, map_zpow, act a ha]
      exact C.zpow_mem (C.inv_mem (mem_zpowers _)) _
    intro a ha
    induction ha using Subgroup.closure_induction_left with
    | one => simp [commutatorElement_def]
    | mul_left a ha b _ ih => exact step a ha b ih
    | inv_mul_cancel a ha b _ ih => rw [inv a ha]; exact step a ha b ih
  apply le_antisymm
  · apply commutator_le.mpr
    intro a ha b hb
    refine extend b (fun c hc => ?_) a ha
    rw [← commutatorElement_inv]
    refine C.inv_mem (extend c (fun d hd => ?_) b hb)
    rcases (show c = x ∨ c = y from hc) with ec|ec <;>
      rcases (show d = x ∨ d = y from hd) with ed|ed <;> rw [ed,ec]
    · simp
    · rw [← commutatorElement_inv]; exact C.inv_mem (mem_zpowers _)
    · exact mem_zpowers _
    · simp
  · apply zpowers_le.mpr
    exact commutator_mem_commutator (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))

open Equiv
public abbrev Sym4 := Perm (Fin 4)

public theorem small_witness (p : ℕ) (hp : p = 2 ∨ p = 3) :
    ∃ K : Subgroup Sym4, Nat.card ↥⁅K,K⁆ = p := by
  let x : Sym4 := swap 0 1
  have hx : x⁻¹ = x := by ext i; fin_cases i <;> rfl
  rcases hp with rfl|rfl
  · let y : Sym4 := swap 0 2 * swap 1 3
    have hy : y⁻¹ = y := by ext i; fin_cases i <;> rfl
    refine ⟨Subgroup.closure {x,y}, ?_⟩
    rw [pair_derived hx hy, Nat.card_zpowers]
    apply orderOf_eq_prime
    · ext i; fin_cases i <;> simp only [pow_succ,pow_zero,commutatorElement_def,hx,hy,x,y,Perm.mul_apply,Perm.one_apply] <;> decide
    · intro he
      have h := congrArg (fun g : Sym4 => g 0) he
      simp only [commutatorElement_def,hx,hy,x,y,Perm.mul_apply,Perm.one_apply] at h
      revert h; decide
  · let y : Sym4 := swap 1 2
    have hy : y⁻¹ = y := by ext i; fin_cases i <;> rfl
    refine ⟨Subgroup.closure {x,y}, ?_⟩
    rw [pair_derived hx hy, Nat.card_zpowers]
    apply orderOf_eq_prime
    · ext i; fin_cases i <;> simp only [pow_succ,pow_zero,commutatorElement_def,hx,hy,x,y,Perm.mul_apply,Perm.one_apply] <;> decide
    · intro he
      have h := congrArg (fun g : Sym4 => g 0) he
      simp only [commutatorElement_def,hx,hy,x,y,Perm.mul_apply,Perm.one_apply] at h
      revert h; decide

end IntegralTest
