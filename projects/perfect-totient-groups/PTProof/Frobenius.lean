module

public import PTProof.Base

@[expose] public section

/-!
The group of affine functions x ↦ a + 7^b x on the field of order 19.
The slope exponent b ranges over the cyclic group of order 3.
-/

namespace PT

@[ext]
structure Frob where
  shift : ZMod 19
  scale : ZMod 3
  deriving Fintype

namespace Frob

def slope (b : ZMod 3) : ZMod 19 := (7 : ZMod 19) ^ b.val

@[simp] theorem slope_zero : slope 0 = 1 := by decide

theorem slope_add : ∀ b c : ZMod 3, slope (b+c) = slope b * slope c := by decide

theorem slope_sum : ∀ b : ZMod 3, b ≠ 0 → 1 + slope b + slope b * slope b = 0 := by decide

instance : Group Frob where
  one := ⟨0,0⟩
  mul x y := ⟨x.shift + slope x.scale * y.shift, x.scale + y.scale⟩
  inv x := ⟨-(slope (-x.scale) * x.shift), -x.scale⟩
  one_mul x := by
    change (⟨0 + slope 0 * x.shift, 0 + x.scale⟩ : Frob) = x
    simp
  mul_one x := by
    change (⟨x.shift + slope x.scale * 0, x.scale + 0⟩ : Frob) = x
    simp
  mul_assoc x y z := by
    ext
    · change x.shift + slope x.scale * y.shift + slope (x.scale + y.scale) * z.shift =
        x.shift + slope x.scale * (y.shift + slope y.scale * z.shift)
      rw [slope_add]
      ring
    · exact add_assoc _ _ _
  inv_mul_cancel x := by
    ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _

theorem pow_translation (a : ZMod 19) (n : ℕ) : (⟨a,0⟩ : Frob)^n = ⟨n*a,0⟩ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    change (⟨n*a + slope 0 * a, 0+0⟩ : Frob) = _
    simp [add_mul]

theorem order_shift (a : ZMod 19) (ha : a ≠ 0) : orderOf (⟨a,0⟩ : Frob) = 19 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply orderOf_eq_prime
  · rw [pow_translation, ZMod.natCast_self, zero_mul]
    rfl
  · exact fun h => ha (congrArg shift h)

theorem order_scale (a : ZMod 19) (b : ZMod 3) (hb : b ≠ 0) :
    orderOf (⟨a,b⟩ : Frob) = 3 := by
  apply orderOf_eq_prime
  · rw [pow_succ, pow_two]
    ext
    · change a + slope b * a + slope (b+b) * a = 0
      rw [slope_add]
      calc
        _ = (1 + slope b + slope b * slope b) * a := by ring
        _ = 0 := by rw [slope_sum b hb, zero_mul]
    · exact (by decide : ∀ c : ZMod 3, c+c+c=0) b
  · exact fun h => hb (congrArg scale h)

theorem three_iff (x : Frob) : orderOf x = 3 ↔ x.scale ≠ 0 := by
  obtain ⟨a,b⟩ := x
  constructor
  · intro h hb
    change b = 0 at hb
    subst b
    by_cases ha : a = 0
    · subst a
      change orderOf (1 : Frob) = 3 at h
      simp at h
    · rw [order_shift a ha] at h
      cases h
  · exact order_scale a b

theorem nineteen_iff (x : Frob) : orderOf x = 19 ↔ x.shift ≠ 0 ∧ x.scale = 0 := by
  obtain ⟨a,b⟩ := x
  change _ ↔ a ≠ 0 ∧ b = 0
  constructor
  · intro h
    by_cases hb : b = 0
    · subst b
      refine ⟨?_, rfl⟩
      rintro rfl
      change orderOf (1 : Frob) = 19 at h
      simp at h
    · rw [order_scale a b hb] at h
      cases h
  · rintro ⟨ha,rfl⟩
    exact order_shift a ha

end Frob

theorem frob_orders (x : Frob) : orderOf x = 1 ∨ orderOf x = 3 ∨ orderOf x = 19 := by
  obtain ⟨a,b⟩ := x
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      exact Or.inl (orderOf_one (G := Frob))
    · exact Or.inr (Or.inr (Frob.order_shift a ha))
  · exact Or.inr (Or.inl (Frob.order_scale a b hb))

theorem frob_card : Nat.card Frob = 57 := by
  let e : Frob ≃ (ZMod 19 × ZMod 3) :=
    ⟨fun x => (x.shift,x.scale), fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, ZMod.card]

private theorem nonzero_card (p : ℕ) [NeZero p] :
    Nat.card {x : ZMod p // x ≠ 0} = p-1 := by
  change Nat.card (({0} : Set (ZMod p))ᶜ : Set (ZMod p)) = _
  rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
    ZMod.card]

theorem frob_three : Nat.card {x : Frob // orderOf x = 3} = 38 := by
  let e : {x : Frob // orderOf x = 3} ≃ (ZMod 19 × {b : ZMod 3 // b ≠ 0}) :=
    ⟨fun x => (x.val.shift, ⟨x.val.scale, (Frob.three_iff _).mp x.property⟩),
     fun y => ⟨⟨y.1,y.2.val⟩,(Frob.three_iff _).mpr y.2.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, nonzero_card, Nat.card_eq_fintype_card, ZMod.card]

theorem frob_nineteen : Nat.card {x : Frob // orderOf x = 19} = 18 := by
  let e : {x : Frob // orderOf x = 19} ≃ {a : ZMod 19 // a ≠ 0} :=
    ⟨fun x => ⟨x.val.shift, ((Frob.nineteen_iff _).mp x.property).1⟩,
     fun y => ⟨⟨y.val,0⟩, Frob.order_shift _ y.property⟩,
     fun x => Subtype.ext (Frob.ext rfl ((Frob.nineteen_iff _).mp x.property).2.symm),
     fun _ => rfl⟩
  rw [Nat.card_congr e, nonzero_card]


theorem frob_noncomm : ¬ IsMulCommutative Frob := by
  intro h
  have hm := isMulCommutative_iff.mp h (⟨1,0⟩ : Frob) ⟨0,1⟩
  have he : (1 : ZMod 19) = 7 := by
    exact congrArg Frob.shift hm
  exact (by decide : (1 : ZMod 19) ≠ 7) he

end PT
