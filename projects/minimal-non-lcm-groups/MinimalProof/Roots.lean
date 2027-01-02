module
public import Mathlib

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

def Good {G : Type} [Group G] (x : G) : Prop :=
  ∀ (k : ℕ) (y : G), orderOf (x^k * y) ∣ (orderOf (x^k)).lcm (orderOf y)

def LCM (G : Type) [Group G] : Prop := ∀ x : G, Good x

variable {G : Type} [Group G]

theorem root_product (h : LCM G) {x y : G} {d : ℕ}
    (hx : x^d = 1) (hy : y^d = 1) : (x*y)^d = 1 := by
  have t := h x 1 y
  rw [pow_one] at t
  exact orderOf_dvd_iff_pow_eq_one.mp (t.trans (Nat.lcm_dvd
    (orderOf_dvd_iff_pow_eq_one.mpr hx) (orderOf_dvd_iff_pow_eq_one.mpr hy)))

theorem fail (h : ¬ LCM G) :
    ∃ (x y : G) (d : ℕ), x^d = 1 ∧ y^d = 1 ∧ (x*y)^d ≠ 1 := by
  unfold LCM Good at h
  push Not at h
  obtain ⟨a,k,y,h⟩ := h
  exact ⟨a^k,y,_,orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
    orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _),
    fun e => h (orderOf_dvd_iff_pow_eq_one.mpr e)⟩

variable {x y : G} {d : ℕ}

theorem power_of_member (hx : x^d = 1) (hy : y ∈ zpowers x) : y^d = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers hy).trans
    (orderOf_dvd_iff_pow_eq_one.mpr hx))

theorem product_in (M : Subgroup G) (h : LCM M) (hx : x ∈ M) (hy : y ∈ M)
    (hxd : x^d = 1) (hyd : y^d = 1) : (x*y)^d = 1 := by
  have fx : (⟨x,hx⟩ : M)^d = 1 := Subtype.ext (by simpa using hxd)
  have fy : (⟨y,hy⟩ : M)^d = 1 := Subtype.ext (by simpa using hyd)
  simpa using congrArg Subtype.val (root_product h fx fy)

variable [Group.IsNilpotent G]

theorem all_in_max (hx : x^d = 1) (hy : y^d = 1)
    (gen : ∀ L : Subgroup G, x ∈ L → y ∈ L → L = ⊤)
    (M : Subgroup G) (hm : IsCoatom M) (hxm : x ∈ M) (hl : LCM M) :
    ∀ z ∈ M, z^d = 1 := by
  have nm : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
  let K : Subgroup G :=
    { carrier := {z | z ∈ M ∧ z^d = 1}
      one_mem' := ⟨M.one_mem,one_pow _⟩
      mul_mem' := fun ha hb =>
        ⟨M.mul_mem ha.1 hb.1,product_in M hl ha.1 hb.1 ha.2 hb.2⟩
      inv_mem' := fun ha => ⟨M.inv_mem ha.1,by rw [inv_pow,ha.2,inv_one]⟩ }
  have nk : K.Normal := by
    constructor
    intro a ha g
    have ha' : a ∈ M ∧ a^d = 1 := ha
    refine ⟨nm.conj_mem _ ha'.1 _,?_⟩
    rw [← MulAut.conj_apply,← map_pow,ha'.2,map_one]
  have eq : K ⊔ zpowers y = ⊤ := gen _ (mem_sup_left (show x ∈ K from ⟨hxm,hx⟩))
    (mem_sup_right (mem_zpowers _))
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp
    (show z ∈ K ⊔ zpowers y by rw [eq]; trivial)
  have ha' : a ∈ M ∧ a^d = 1 := ha
  exact product_in M hl ha'.1 ((M.mul_mem_cancel_left ha'.1).mp hz) ha'.2 (power_of_member hy hb)


variable {p : ℕ}
omit [Group.IsNilpotent G] in
theorem power_mem (hp : p.Prime) (A : Subgroup G) [A.Normal] (ha : A.index = p)
    {x : G} (hx : x ∉ A) {k : ℕ} (hk : x^k ∈ A) : p ∣ k := by
  let : Fact p.Prime := ⟨hp⟩
  have he : orderOf (x : G ⧸ A) = p := by
    apply orderOf_eq_prime
    · exact orderOf_dvd_iff_pow_eq_one.mp
        ((_root_.orderOf_dvd_natCard _).trans (A.index_eq_card.symm.trans ha).dvd)
    · exact fun e => hx ((QuotientGroup.eq_one_iff x).mp e)
  rw [← he,orderOf_dvd_iff_pow_eq_one]
  simpa using (QuotientGroup.eq_one_iff (x^k)).mpr hk



end LCMBound
end
