module

public import Mathlib

@[expose] public section

namespace AC
open SemidirectProduct

/-- A cyclic normal factor of coprime order records the character of each
element. Every automorphism of a subgroup containing that factor preserves
the character, because conjugation on the cyclic factor is a power map. -/
theorem recognize {N B A : Type} [CommGroup N] [Finite N] [IsCyclic N]
    [CommGroup B] [Finite B] [CommGroup A] (f : B →* A) (α : A →* MulAut N)
    (hi : Function.Injective α) (hc : (Nat.card N).Coprime (Nat.card B))
    (K : Subgroup (N ⋊[α.comp f] B)) (hn : ∀ a : N, inl a ∈ K)
    (e : K ≃* K) (x : K) : f (e x).val.right = f x.val.right := by
  obtain ⟨t, ht⟩ := (α (f x.val.right)).toMonoidHom.map_cyclic
  change ∀ a : N, α (f x.val.right) a = a ^ t at ht
  apply hi
  apply MulEquiv.ext
  intro a
  let z : K := ⟨inl a, hn a⟩
  let y := e.symm z
  have hy : y.val.right = 1 := by
    have hz : z ^ Nat.card N = 1 := by
      apply Subtype.ext
      change (inl a : N ⋊[α.comp f] B) ^ Nat.card N = 1
      rw [← map_pow, pow_card_eq_one', map_one]
    have hy' : y ^ Nat.card N = 1 := by
      rw [show y = e.symm z from rfl, ← map_pow, hz, map_one]
    have hd : orderOf y.val.right ∣ Nat.card N := by
      apply orderOf_dvd_of_pow_eq_one
      change (rightHom y.val) ^ Nat.card N = 1
      rw [← map_pow, ← Subgroup.coe_pow, hy']
      rfl
    exact orderOf_eq_one_iff.mp ((hc.of_dvd_left hd).eq_one_of_dvd (orderOf_dvd_natCard _))
  have hx : x * y = y ^ t * x := by
    apply Subtype.ext
    have hyl : y.val = inl y.val.left := SemidirectProduct.ext rfl hy
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_zpow, hyl, ← map_zpow]
    apply SemidirectProduct.ext
    · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
        MonoidHom.comp_apply, ht, mul_comm]
    · simp only [mul_right, right_inl, mul_one, one_mul]
  have he := congrArg e hx
  rw [map_mul, map_mul, map_zpow, show e y = z from e.apply_symm_apply z] at he
  have he' : (e x).val * inl a = (inl a) ^ t * (e x).val := congrArg Subtype.val he
  rw [← map_zpow] at he'
  have hleft := congrArg SemidirectProduct.left he'
  simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
    MonoidHom.comp_apply] at hleft
  rw [ht]
  exact mul_left_cancel (hleft.trans (mul_comm _ _))

end AC
