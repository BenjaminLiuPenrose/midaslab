module

public import CsdProof.Setup

@[expose] public section

namespace Csd.Family

variable {p n : ℕ}

instance (a : V n) : Decidable (odd a) := by unfold odd; infer_instance

@[simp] theorem not_odd_one : ¬ odd (1 : V n) := by
  change ¬ (0 : ZMod (2^(n+2))).val % 2 = 1
  simp

theorem odd_mul (a b : V n) : odd (a * b) ↔ ¬(odd a ↔ odd b) := by
  have d : 2 ∣ 2^(n+2) := dvd_pow_self _ (by omega)
  change (a.toAdd.1 + b.toAdd.1).val % 2 = 1 ↔ _
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ d]
  unfold odd
  omega

@[simp] theorem odd_inv (a : V n) : odd a⁻¹ ↔ odd a := by
  have h := odd_mul a⁻¹ a
  rw [inv_mul_cancel] at h
  exact not_not.mp (mt h.mpr not_odd_one)

theorem card_V (n : ℕ) : Nat.card (V n) = 2^(n+2) * (4*2) := by
  change Nat.card (ZMod (2^(n+2)) × ZMod 4 × ZMod 2) = _
  rw [Nat.card_prod,Nat.card_prod,Nat.card_zmod,Nat.card_zmod,Nat.card_zmod]

theorem coprime_V [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    p.Coprime (Nat.card (V n)) := by
  have co : p.Coprime 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd (by decide) h).not_gt hp)
  rw [card_V]
  exact (co.pow_right _).mul_right (show p.Coprime (2^3) from co.pow_right _)

/-- A cyclic group acted on by the parity of the first factor of V. -/
@[ext] structure W (p n : ℕ) where
  x : ZMod p
  a : V n

instance [NeZero p] : Fintype (W p n) :=
  Fintype.ofEquiv (ZMod p × V n) {
    toFun := fun x => ⟨x.1,x.2⟩
    invFun := fun v => (v.x,v.a)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

instance : One (W p n) := ⟨⟨0,1⟩⟩
instance : Mul (W p n) := ⟨fun u v => ⟨u.x + (if odd u.a then -v.x else v.x), u.a*v.a⟩⟩
instance : Inv (W p n) := ⟨fun u => ⟨if odd u.a then u.x else -u.x,u.a⁻¹⟩⟩

theorem mul_x (u v : W p n) : (u*v).x = u.x + (if odd u.a then -v.x else v.x) := rfl
@[simp] theorem mul_a (u v : W p n) : (u*v).a = u.a*v.a := rfl
@[simp] theorem one_a : (1 : W p n).a = 1 := rfl
@[simp] theorem one_x : (1 : W p n).x = 0 := rfl
@[simp] theorem inv_a (u : W p n) : (u⁻¹).a = u.a⁻¹ := rfl
theorem inv_x (u : W p n) : (u⁻¹).x = if odd u.a then u.x else -u.x := rfl

instance : Group (W p n) where
  mul_assoc u v w := by
    apply W.ext
    · by_cases h : odd u.a <;> by_cases k : odd v.a <;>
        simp [mul_x,odd_mul,h,k] <;> abel
    · exact mul_assoc u.a v.a w.a
  mul_one u := by apply W.ext <;> simp [mul_x]
  one_mul u := by apply W.ext <;> simp [mul_x]
  inv_mul_cancel u := by
    apply W.ext
    · by_cases h : odd u.a <;> simp [mul_x,inv_x,h]
    · simp

def proj : W p n →* V n where
  toFun := W.a
  map_one' := rfl
  map_mul' _ _ := rfl

def lift (i : ZMod p) : V n →* W p n where
  toFun a := ⟨if odd a then i else 0,a⟩
  map_one' := by simp; rfl
  map_mul' a b := by
    apply W.ext
    · rw [mul_x]
      by_cases h : odd a <;> by_cases k : odd b <;> simp [odd_mul,h,k]
    · rfl

@[simp] theorem lift_a (i : ZMod p) (a : V n) : (lift i a).a = a := rfl
theorem lift_x (i : ZMod p) (a : V n) : (lift i a).x = if odd a then i else 0 := rfl

def u : W p n := ⟨1,1⟩

def full (B : Subgroup (V n)) : Subgroup (W p n) := B.comap proj

def graph (i : ZMod p) (B : Subgroup (V n)) : Subgroup (W p n) := B.map (lift i)

theorem mem_full {B : Subgroup (V n)} {v : W p n} : v ∈ full B ↔ v.a ∈ B := Iff.rfl

theorem mem_graph {i : ZMod p} {B : Subgroup (V n)} {v : W p n} :
    v ∈ graph i B ↔ v.a ∈ B ∧ v.x = if odd v.a then i else 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ha,rfl⟩
  · rintro ⟨ha,hx⟩
    exact ⟨v.a,ha,W.ext hx.symm rfl⟩

end Csd.Family
