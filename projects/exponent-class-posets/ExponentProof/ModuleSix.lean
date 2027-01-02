module
public import ExponentProof.Rotation
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
namespace Sharp
open Equiv Equiv.Perm SemidirectProduct Monoid
abbrev F := ZMod 3
def normed : AddSubgroup (I → F) where
  carrier := {x | x 5 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    exact (congrArg₂ (· + ·) (show x 5 = 0 from hx) (show y 5 = 0 from hy)).trans (add_zero _)
  neg_mem' := by
    intro x hx
    exact (congrArg Neg.neg (show x 5 = 0 from hx)).trans neg_zero

abbrev V := Multiplicative normed
def atV (v : V) (i : I) : F := v.toAdd.val i
theorem at5 (v : V) : atV v 5 = 0 := v.toAdd.property
theorem at1 (i : I) : atV 1 i = 0 := rfl
theorem atMul (v w : V) (i : I) : atV (v*w) i = atV v i + atV w i := rfl
theorem vext {v w : V} (h : ∀ i, atV v i = atV w i) : v = w :=
  Multiplicative.toAdd.injective (Subtype.ext (funext h))
theorem thrice (a : F) : a + a + a = 0 := by
  rw [← two_mul,← add_one_mul, show (2:F)+1 = 0 by decide, zero_mul]

theorem cubeV (v : V) : v^3 = 1 := by
  apply vext
  intro i
  rw [pow_succ,sq,atMul,atMul,at1,thrice]

def move (g : A) (v : V) : V :=
  Multiplicative.ofAdd ⟨fun i => atV v (g.val⁻¹ i) - atV v (g.val⁻¹ 5), sub_self _⟩

theorem coord (g : A) (v : V) (i : I) :
    atV (move g v) i = atV v (g.val⁻¹ i) - atV v (g.val⁻¹ 5) := rfl

theorem move_one (v : V) : move 1 v = v := by
  apply vext
  intro i
  change atV v i - atV v 5 = _
  rw [at5,sub_zero]

theorem moves (g h : A) (v : V) : move (g*h) v = move g (move h v) := by
  apply vext
  intro i
  simp only [coord, Subgroup.coe_mul,mul_inv_rev,Perm.mul_apply]
  abel

def act : A →* MulAut V where
  toFun g :=
    { toFun := move g
      invFun := move g⁻¹
      left_inv := fun v => by rw [← moves,inv_mul_cancel,move_one]
      right_inv := fun v => by rw [← moves,mul_inv_cancel,move_one]
      map_mul' := by
        intro v w
        apply vext
        intro i
        simp only [coord,atMul]
        abel }
  map_mul' g h := MulEquiv.ext (moves g h)
  map_one' := MulEquiv.ext move_one

abbrev E := V ⋊[act] A
abbrev proj : E →* A := rightHom
abbrev secA : A →* E := inr

instance finiteE : Finite E := Finite.of_equiv (V × A) equivProd.symm

theorem ker3 (x : E) (h : proj x = 1) : x^3 = 1 := by
  have e : x = inl x.left := by
    apply SemidirectProduct.ext
    · rfl
    exact h
  rw [e, ← map_pow,cubeV,map_one]

def diff (v : V) (i j : I) := atV v i - atV v j

theorem dif_mul (v w : V) (i j : I) :
    diff (v*w) i j = diff v i j + diff w i j := by
  simp only [diff,atMul]
  abel

theorem dif_act (g : A) (v : V) (i j : I) :
    diff (act g v) i j = diff v (g.val⁻¹ i) (g.val⁻¹ j) := by
  change diff (move g v) i j = _
  simp only [diff,coord]
  abel

def norm (g : A) (v : V) (i j : I) :=
  diff v i j + diff v (g.val⁻¹ i) (g.val⁻¹ j) +
    diff v (g.val⁻¹ (g.val⁻¹ i)) (g.val⁻¹ (g.val⁻¹ j))

theorem cube_norm (x : E) (i j : I) :
    diff (x^3).left i j = norm (proj x) x.left i j := by
  rw [pow_succ,sq,mul_left,mul_left,mul_right,dif_mul,dif_mul,dif_act,dif_act]
  simp only [Subgroup.coe_mul,mul_inv_rev,Perm.mul_apply]
  rfl

end Sharp
