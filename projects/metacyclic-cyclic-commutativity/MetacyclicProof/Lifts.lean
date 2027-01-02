module
public import MetacyclicProof.CyclicKer

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] (f : G →* Q) [IsCyclic f.ker]
variable {x y z : G}

def foot (x : G) : G := x ^ orderOf (f x)
def scale (x y : G) : ℕ := Nat.lcm (orderOf (foot f x)) (orderOf (foot f y))
def diff (X Y : G) (i : ℕ) := X^i / Y^i
def traceSet (X Y : G) (b : ℕ) : Finset G :=
  (Finset.range (orderOf (f X))).image fun i => diff X Y i ^ b

structure Match (x y X Y : G) : Prop where
  left : X ∈ zpowers x
  right : Y ∈ zpowers y
  agree : f X = f Y
  full : zpowers (f x) ⊓ zpowers (f y) = zpowers (f X)

theorem finitePower {A : Type*} [Group A] {a c : A} (h : c ∈ zpowers a)
    (hp : 0 < orderOf a) : ∃ i < orderOf a, a^i = c := by
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp h
  refine ⟨(i % (orderOf a : ℤ)).toNat,?_,?_⟩
  · have h1 := Int.emod_lt_of_pos i (show 0 < (orderOf a : ℤ) by omega)
    omega
  · rw [← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    rw [zpow_mod_orderOf]

theorem exists_match [IsCyclic Q] [Finite Q] (x y : G) : ∃ X Y, Match f x y X Y := by
  let H := zpowers (f x) ⊓ zpowers (f y)
  obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have e : zpowers c.val = H := eq_of_le_of_card_ge (zpowers_le.mpr c.property) (by
    rw [Nat.card_zpowers,Subgroup.orderOf_coe,hc])
  have hl : c.val ∈ (zpowers x).map f := by rw [MonoidHom.map_zpowers]; exact c.property.1
  have hr : c.val ∈ (zpowers y).map f := by rw [MonoidHom.map_zpowers]; exact c.property.2
  obtain ⟨X,hX,ex⟩ := hl
  obtain ⟨Y,hY,ey⟩ := hr
  exact ⟨X,Y,hX,hY,ex.trans ey.symm, by rw [ex];exact e.symm⟩

theorem foot_mem (x : G) : foot f x ∈ f.ker := by
  rw [MonoidHom.mem_ker,foot,map_pow,pow_orderOf_eq_one]

theorem foot_le (x : G) : zpowers (foot f x) ≤ zpowers x :=
  zpowers_le.mpr ((zpowers x).pow_mem (mem_zpowers _) _)

theorem foot_in {a : G} (h : a ∈ zpowers x) (ha : a ∈ f.ker) :
    a ∈ zpowers (foot f x) := by
  obtain ⟨i,rfl⟩ := natPower h
  rw [MonoidHom.mem_ker,map_pow] at ha
  obtain ⟨j,hj⟩ := orderOf_dvd_iff_pow_eq_one.mpr ha
  rw [hj,pow_mul]
  exact (zpowers (foot f x)).pow_mem (mem_zpowers _) _

theorem diff_ker {X Y : G} (e : f X = f Y) (i : ℕ) : diff X Y i ∈ f.ker := by
  rw [MonoidHom.mem_ker,diff,map_div,map_pow,map_pow,e,div_self']

variable {X Y : G}

theorem diff_pair (h : Match f x y X Y) (i : ℕ) : diff X Y i ∈ pair x y :=
  ⟨_,(zpowers x).pow_mem h.left i,_,(zpowers y).inv_mem ((zpowers y).pow_mem h.right i),
    (div_eq_mul_inv _ _).symm⟩

end
end MetaCsd
