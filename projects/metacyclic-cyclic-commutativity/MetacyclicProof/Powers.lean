module
public import MetacyclicProof.Return

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] (f : G →* Q) [IsCyclic f.ker]
variable {x y z : G}

variable {X Y : G}

theorem affine (e : f X = f Y) (b i j : ℕ) :
    diff X Y (i+j) ^ b = diff X Y i ^ b ↔ diff X Y j ^ b = diff X Y 0 ^ b := by
  have he : diff X Y (i+j) = X^i * diff X Y j * (X^i)⁻¹ * diff X Y i := by
    simp only [diff,div_eq_mul_inv,pow_add]
    group
  have h := ker_comm f (Subgroup.Normal.conj_mem _ (diff_ker f e j) (X^i))
    (diff_ker f e i)
  rw [he,h.mul_pow,conj_pow]
  simp [show diff X Y 0 = 1 by simp [diff],mul_inv_eq_one, mul_eq_left, mul_eq_right]

theorem returns (h : Match f x y X Y) :
    diff X Y (orderOf (f X)) ^ scale f x y = diff X Y 0 ^ scale f x y := by
  let d := orderOf (f X)
  have hX : X^d ∈ f.ker := foot_mem f X
  have hY : Y^d ∈ f.ker := by
    unfold d
    rw [h.agree]
    exact foot_mem f Y
  have ha := foot_in f ((zpowers x).pow_mem h.left d) hX
  have hb := foot_in f ((zpowers y).pow_mem h.right d) hY
  have hx : (X^d)^scale f x y = 1 := kill ha (Nat.dvd_lcm_left _ _)
  have hy : (Y^d)^scale f x y = 1 := kill hb (Nat.dvd_lcm_right _ _)
  change (X^d / Y^d)^scale f x y = _
  rw [div_eq_mul_inv,(ker_comm f hX hY).inv_right.mul_pow,inv_pow,hx,hy]
  simp [diff]

def fast (x y X Y : G) : Prop :=
  let b := scale f x y
  let m := orderOf ((X/Y)^b)
  (cross x y ^ b)^m = 1 ∧ diff X Y m ^ b = 1 ∧
    ∀ p : ℕ, p.Prime → p ∣ m → diff X Y (m/p) ^ b ≠ 1

theorem powers [Finite Q] [IsCyclic Q] (h : Match f x y X Y) :
    Perm (zpowers x) (zpowers y) ↔ fast f x y X Y := by
  let b := scale f x y
  let u := fun i => diff X Y i ^ b
  have hc := check_primes u (affine f h.agree b) (orderOf_pos (f X))
    (returns f h) (orderOf_pos ((X/Y)^b))
  rw [show u 0 = 1 by simp [u,diff]] at hc
  rw [criterion f h]
  exact and_congr_right fun _ => hc

end
end MetaCsd
