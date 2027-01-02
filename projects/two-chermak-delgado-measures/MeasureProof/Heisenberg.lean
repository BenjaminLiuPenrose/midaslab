module

public import MeasureProof.Measure

@[expose] public section
open Subgroup

namespace CD

abbrev Plane (p d : ℕ) := (Fin d → ZMod p) × (Fin d → ZMod p)

@[ext] structure Heis (p d : ℕ) where
  v : Plane p d
  z : ZMod p

namespace Heis

variable {p d : ℕ} [hp : Fact p.Prime]


def times (a b : Heis p d) : Heis p d := ⟨a.v+b.v, a.z+b.z+a.v.1 ⬝ᵥ b.v.2⟩
def inverse (a : Heis p d) : Heis p d := ⟨-a.v,-a.z+a.v.1 ⬝ᵥ a.v.2⟩
instance : Group (Heis p d) where
  one := ⟨0,0⟩
  mul := times
  inv := inverse
  one_mul a := by change times ⟨0,0⟩ a = a; simp [times]
  mul_one a := by change times a ⟨0,0⟩ = a; simp [times]
  mul_assoc a b c := by
    change times (times a b) c = times a (times b c)
    simp [times,add_assoc,add_dotProduct,dotProduct_add]
    abel
  inv_mul_cancel a := by
    change times (inverse a) a = ⟨0,0⟩
    simp [times,inverse,neg_dotProduct]

def coords : Heis p d ≃ Plane p d × ZMod p where
  toFun a := (a.v,a.z)
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (Heis p d) := Finite.of_equiv _ coords.symm

omit hp in
lemma size : Nat.card (Heis p d) = p^(2*d+1) := by
  rw [Nat.card_congr coords]
  simp only [Plane,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_zmod,
    two_mul,pow_add,pow_one]

def pr : Heis p d →* Multiplicative (Plane p d) where
  toFun a := Multiplicative.ofAdd a.v
  map_one' := rfl
  map_mul' _ _ := rfl

lemma onto : Function.Surjective (pr (p := p) (d := d)) :=
  fun x => ⟨⟨x.toAdd,0⟩,rfl⟩

lemma ksize : Nat.card (pr (p := p) (d := d)).ker = p := by
  let e : (pr (p := p) (d := d)).ker ≃ ZMod p := {
    toFun := fun a => a.val.z
    invFun := fun z => ⟨⟨0,z⟩,rfl⟩
    left_inv := fun a => Subtype.ext (Heis.ext
      (show 0 = a.val.v from congrArg Multiplicative.toAdd
        (MonoidHom.mem_ker.mp a.property).symm) rfl)
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_zmod p)

def form : LinearMap.BilinForm (ZMod p) (Plane p d) :=
  LinearMap.mk₂ _ (fun a b => a.1 ⬝ᵥ b.2 - b.1 ⬝ᵥ a.2)
    (by intros; simp [add_dotProduct,dotProduct_add]; abel)
    (by intros; simp [smul_dotProduct,dotProduct_smul,mul_sub])
    (by intros; simp [add_dotProduct,dotProduct_add]; abel)
    (by intros; simp [smul_dotProduct,dotProduct_smul,mul_sub])

lemma nd : (form (p := p) (d := d)).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  apply eq_bot_iff.mpr
  intro x hx
  have e := LinearMap.mem_ker.mp hx
  change x = 0
  apply Prod.ext <;> funext i
  · have h := LinearMap.congr_fun e (0, Pi.single i 1)
    change x.1 ⬝ᵥ Pi.single i 1 - 0 ⬝ᵥ x.2 = 0 at h
    simpa [dotProduct_single] using h
  · have h := LinearMap.congr_fun e (Pi.single i 1, 0)
    change x.1 ⬝ᵥ 0 - Pi.single i 1 ⬝ᵥ x.2 = 0 at h
    simpa [single_dotProduct] using h

lemma comm (a b : Heis p d) : a * b = b * a ↔ form a.v b.v = 0 := by
  rw [Heis.ext_iff]
  change a.v + b.v = b.v + a.v ∧
    a.z+b.z+a.v.1 ⬝ᵥ b.v.2 = b.z+a.z+b.v.1 ⬝ᵥ a.v.2 ↔
    a.v.1 ⬝ᵥ b.v.2 - b.v.1 ⬝ᵥ a.v.2 = 0
  rw [add_comm a.v,add_comm a.z,sub_eq_zero]
  simp

end Heis
end CD
