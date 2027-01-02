module
public import MetacyclicProof.Test

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] (f : G →* Q) [IsCyclic f.ker]
variable {x y z : G}

theorem power_card (x : G) {d : ℕ} (h : d ∣ orderOf x) :
    ∃ y ∈ zpowers x, orderOf y = d := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < k := Nat.pos_of_dvd_of_pos ⟨d,hk.trans (mul_comm _ _)⟩ (orderOf_pos x)
  exact ⟨x^k,(zpowers x).pow_mem (mem_zpowers _) _,by
    rw [orderOf_pow_of_dvd hp.ne' (by rw [hk];exact dvd_mul_left _ _),hk,
      Nat.mul_div_cancel _ hp]⟩

theorem cyclicOverlap [IsCyclic G] (x y : G) :
    Nat.card ↥(zpowers x ⊓ zpowers y : Subgroup G) = Nat.gcd (orderOf x) (orderOf y) := by
  apply Nat.dvd_antisymm
  · rw [← Nat.card_zpowers,← Nat.card_zpowers y]
    exact Nat.dvd_gcd (card_dvd_of_le inf_le_left) (card_dvd_of_le inf_le_right)
  · obtain ⟨u,hu,eq⟩ := power_card x (Nat.gcd_dvd_left (orderOf x) (orderOf y))
    rw [← eq,← Nat.card_zpowers]
    apply card_dvd_of_le
    apply le_inf (zpowers_le.mpr hu)
    rw [IsCyclic.subgroup_le_iff_card_dvd,Nat.card_zpowers,Nat.card_zpowers,eq]
    exact Nat.gcd_dvd_right _ _

variable [Finite Q] [IsCyclic Q]

def aligned (x y : G) (i j : ℕ) : Prop :=
  f x ^ i = f y ^ j ∧ orderOf (f x ^ i) = Nat.gcd (orderOf (f x)) (orderOf (f y))

theorem aligned_iff (x y : G) (i j : ℕ) :
    aligned f x y i j ↔ Match f x y (x^i) (y^j) := by
  unfold aligned
  rw [← map_pow,← map_pow,← cyclicOverlap]
  constructor
  · rintro ⟨he,ho⟩
    refine ⟨(zpowers x).pow_mem (mem_zpowers _) _,
      (zpowers y).pow_mem (mem_zpowers _) _,he,Eq.symm (eq_of_le_of_card_ge ?_ ?_)⟩
    · apply zpowers_le.mpr
      constructor
      · rw [map_pow];exact (zpowers _).pow_mem (mem_zpowers _) _
      · rw [he,map_pow];exact (zpowers _).pow_mem (mem_zpowers _) _
    · rw [Nat.card_zpowers,ho]
  · exact fun h => ⟨h.agree,by rw [h.full,Nat.card_zpowers]⟩

theorem bounded (x y : G) : ∃ i < orderOf (f x), ∃ j < orderOf (f y), aligned f x y i j := by
  obtain ⟨X,Y,h⟩ := exists_match f x y
  have hx : f X ∈ zpowers (f x) := by rw [← MonoidHom.map_zpowers];exact ⟨_,h.left,rfl⟩
  have hy : f Y ∈ zpowers (f y) := by rw [← MonoidHom.map_zpowers];exact ⟨_,h.right,rfl⟩
  obtain ⟨i,hi,ei⟩ := finitePower hx (orderOf_pos _)
  obtain ⟨j,hj,ej⟩ := finitePower hy (orderOf_pos _)
  refine ⟨i,hi,j,hj,?_⟩
  rw [aligned,ei,ej,← cyclicOverlap,h.full,Nat.card_zpowers]
  exact ⟨h.agree,rfl⟩

end
end MetaCsd
