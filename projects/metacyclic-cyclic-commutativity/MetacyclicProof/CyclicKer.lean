module
public import MetacyclicProof.Permute

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] (f : G →* Q) [IsCyclic f.ker]
variable {x y z : G}

theorem ker_comm (hx : x ∈ f.ker) (hy : y ∈ f.ker) : Commute x y := by
  letI := IsCyclic.commGroup (α := f.ker)
  exact congrArg Subtype.val (mul_comm (⟨x,hx⟩ : f.ker) ⟨y,hy⟩)

theorem linear (hx : x ∈ f.ker) (hy : y ∈ f.ker) (hd : x ^ orderOf y = 1) :
    x ∈ zpowers y := by
  let X : f.ker := ⟨x,hx⟩
  let Y : f.ker := ⟨y,hy⟩
  have h : zpowers X ≤ zpowers Y := by
    rw [IsCyclic.subgroup_le_iff_card_dvd,Nat.card_zpowers,Nat.card_zpowers,
      ← Subgroup.orderOf_coe,← Subgroup.orderOf_coe Y]
    exact orderOf_dvd_iff_pow_eq_one.mpr hd
  obtain ⟨i,hi⟩ := natPower (h (mem_zpowers X))
  exact mem_powers_iff_mem_zpowers.mp ((Submonoid.mem_powers_iff _ _).mpr
    ⟨i,congrArg Subtype.val hi⟩)

theorem normal (hx : x ∈ f.ker) : (zpowers x).Normal := by
  refine ⟨fun y hy g => ?_⟩
  apply linear f (Subgroup.Normal.conj_mem y (zpowers_le.mpr hx hy) g) hx
  obtain ⟨i,rfl⟩ := natPower hy
  rw [conj_pow,← pow_mul,mul_comm i,pow_mul,pow_orderOf_eq_one,one_pow,mul_one,mul_inv_cancel]

theorem split (hx : x ∈ f.ker) (hy : y ∈ f.ker) (hz : z ∈ f.ker)
    (hd : z ^ Nat.lcm (orderOf x) (orderOf y) = 1) :
    z ∈ pair x y := by
  let S := zpowers x ⊔ zpowers y
  have hs : S ≤ f.ker := sup_le (zpowers_le.mpr hx) (zpowers_le.mpr hy)
  have hd' : orderOf z ∣ Nat.card S := by
    apply (orderOf_dvd_iff_pow_eq_one.mpr hd).trans
    rw [← Nat.card_zpowers,← Nat.card_zpowers y]
    exact Nat.lcm_dvd (card_dvd_of_le (show zpowers x ≤ S from le_sup_left))
      (card_dvd_of_le (show zpowers y ≤ S from le_sup_right))
  have : IsCyclic S := isCyclic_of_injective (Subgroup.inclusion hs) (Subgroup.inclusion_injective hs)
  obtain ⟨w,hw⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
  rw [← hw,← Subgroup.orderOf_coe] at hd'
  have t := linear f hz (hs w.property) (orderOf_dvd_iff_pow_eq_one.mp hd')
  have hh : z ∈ S := zpowers_le.mpr w.property t
  letI := normal f hy
  exact (Set.ext_iff.mp (Subgroup.mul_normal (zpowers x) (zpowers y)) z).mp hh

end
end MetaCsd
