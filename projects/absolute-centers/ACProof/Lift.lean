module

public import ACProof.Marker
public import ACProof.Base

@[expose] public section

namespace AC
open SemidirectProduct

variable {N B A : Type} [CommGroup N] [Finite N] [IsCyclic N]
    [CommGroup B] [Finite B] [CommGroup A] (f : B →* A) (α : A →* MulAut N)
    (K : Subgroup (N ⋊[α.comp f] B))

omit [Finite N] [IsCyclic N] [Finite B] in
private theorem right_central (b : B) (hb : f b = 1) (u : N ⋊[α.comp f] B) :
    u * inr b = inr b * u := by
  apply SemidirectProduct.ext <;> simp [hb, mul_comm]

omit [Finite N] [IsCyclic N] [Finite B] in
/-- Raising any lift of a kernel element to the order of the normal factor
eliminates its left coordinate. A second power recovers the desired right coordinate. -/
private theorem recover (b : B) (hb : f b = 1) (m : ℕ) (hm : (b ^ Nat.card N) ^ m = b)
    (u : N ⋊[α.comp f] B) (hu : u.right = b) :
    (u ^ Nat.card N) ^ m = inr b := by
  have he : u = inl u.left * inr b := by rw [← hu, inl_left_mul_inr_right]
  have hcomm : Commute (inl u.left : N ⋊[α.comp f] B) (inr b) :=
    right_central f α b hb _
  rw [he, hcomm.mul_pow, ← map_pow, pow_card_eq_one', map_one, one_mul,
    ← map_pow, ← map_pow, hm]

omit [Finite N] [IsCyclic N] [Finite B] in
/-- Every kernel element occurring in the projection of K lifts to a central
element of K of precisely the same order. -/
theorem liftcentral (hc : (Nat.card N).Coprime (Nat.card B)) (b : B)
    (hb : f b = 1) (h : ∃ x : K, x.val.right = b) :
    ∃ z : K, z.val.right = b ∧ z ∈ Subgroup.center K ∧ orderOf z = orderOf b := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.of_dvd_right (orderOf_dvd_natCard b))
  have hmK : inr b ∈ K := by
    rw [← recover f α b hb m hm x.val hx]
    exact K.pow_mem (K.pow_mem x.property _) _
  let z : K := ⟨inr b, hmK⟩
  refine ⟨z, rfl, Subgroup.mem_center_iff.mpr ?_, ?_⟩
  · intro u
    exact Subtype.ext (right_central f α b hb u.val)
  · rw [← Subgroup.orderOf_coe z]
    exact orderOf_injective inr inr_injective b

/-- On a subgroup containing the whole cyclic factor, the nth powers of
the projected elements lift into the absolute center. -/
theorem fixedlift (hi : Function.Injective α) (hc : (Nat.card N).Coprime (Nat.card B))
    (hn : ∀ a : N, inl a ∈ K) (n : ℕ) (hf : ∀ b : B, f b = 1 ↔ b^n = 1)
    (ha : ∀ a : A, a^n = 1) (x : K) : ∃ z : L K, z.val.val.right = x.val.right ^ n := by
  let b := x.val.right ^ n
  have hb : f b = 1 := by unfold b; rw [map_pow, ha]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.of_dvd_right (orderOf_dvd_natCard b))
  let w : K := ((x ^ n) ^ Nat.card N) ^ m
  have hpow (y : K) (hy : y.val.right ^ n = b) :
      (((y ^ n) ^ Nat.card N) ^ m : K).val = inr b := by
    rw [Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_pow]
    apply recover f α b hb m hm
    change rightHom (y.val ^ n) = b
    rw [map_pow]
    exact hy
  have hw : w.val = inr b := hpow x rfl
  refine ⟨⟨w, mem_L.mpr ?_⟩, congrArg SemidirectProduct.right hw⟩
  intro e
  have he := recognize f α hi hc K hn e x
  have he' : (e x).val.right ^ n = b := by
    have hk := (hf ((e x).val.right / x.val.right)).mp (by rw [map_div]; exact div_eq_one.mpr he)
    rw [div_pow] at hk
    exact div_eq_one.mp hk
  apply Subtype.ext
  change (e (((x ^ n) ^ Nat.card N) ^ m)).val = w.val
  rw [map_pow, map_pow, map_pow, hpow _ he', hw]

end AC
