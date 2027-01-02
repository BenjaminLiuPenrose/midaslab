module
public import MinimalProof.Core

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}
theorem lowered (hg : IsPGroup p G) {d : ℕ} (hx : x^d = 1) (hy : y^(d*p) = 1)
    (gen : ∀ L : Subgroup G, x ∈ L → y ∈ L → L = ⊤)
    (M : Subgroup G) (hm : IsCoatom M) (hxm : x ∈ M) (hl : LCM M) :
    ∀ z ∈ M, z^d = 1 := by
  have := hg.isNilpotent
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
  have hbm := (M.mul_mem_cancel_left ha'.1).mp hz
  apply product_in M hl ha'.1 hbm ha'.2
  obtain ⟨k,rfl⟩ := power_nat hb
  obtain ⟨r,rfl⟩ := power_mem hp.out M (idx hg hm) (avoid gen hm hxm) hbm
  rw [pow_mul,← pow_mul, Nat.mul_comm r d, pow_mul,← pow_mul y, Nat.mul_comm p d,hy,one_pow]



theorem max_pow (hg : IsPGroup p G) (ha : IsCoatom A) (z : G) :
    z^p ∈ A := by
  have := norm hg ha
  simpa only [idx hg ha] using A.pow_index_mem z

theorem line_floor (hg : IsPGroup p G) (gen : Pair x y)
    (ha : IsCoatom A) (hx : x ∈ A) (hl : LCM A) {k : ℕ}
    (hy : y^(p^k) = 1) (hh : ∃ z : G, z^(p^k) ≠ 1) : p^k ∣ orderOf x := by
  obtain ⟨e,he⟩ := IsPGroup.iff_orderOf.mp hg x
  rw [he]
  apply Nat.pow_dvd_pow
  by_contra! h
  obtain _|k := k
  · omega
  have he' : x^(p^k) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (he.dvd.trans (Nat.pow_dvd_pow _ (by omega)))
  obtain ⟨z,hz⟩ := hh
  rw [pow_succ] at hy hz
  apply hz
  rw [pow_mul']
  exact lowered hg he' hy gen A ha hx hl _ (max_pow hg ha z)

omit [Finite G] in
theorem witness (hg : IsPGroup p G) (hn : ¬ LCM G) :
    ∃ (k : ℕ) (x y : G), x^(p^k) = 1 ∧ y^(p^k) = 1 ∧ (x*y)^(p^k) ≠ 1 := by
  obtain ⟨x,y,d,hx,hy,hxy⟩ := fail hn
  obtain ⟨i,hi⟩ := IsPGroup.iff_orderOf.mp hg x
  obtain ⟨j,hj⟩ := IsPGroup.iff_orderOf.mp hg y
  have h : p^(max i j) ∣ d := by
    rcases le_total i j with hij|hji
    · rw [max_eq_right hij,← hj]; exact orderOf_dvd_iff_pow_eq_one.mpr hy
    · rw [max_eq_left hji,← hi]; exact orderOf_dvd_iff_pow_eq_one.mpr hx
  refine ⟨max i j,x,y,orderOf_dvd_iff_pow_eq_one.mp (hi.dvd.trans (Nat.pow_dvd_pow _ (le_max_left _ _))),
    orderOf_dvd_iff_pow_eq_one.mp (hj.dvd.trans (Nat.pow_dvd_pow _ (le_max_right _ _))),?_⟩
  exact fun e => hxy (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr e).trans h))

end LCMBound
end
