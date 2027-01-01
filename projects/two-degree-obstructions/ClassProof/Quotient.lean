module

public import ClassProof.Weights
public import ClassProof.Orbit

@[expose] public section

namespace Rel

open scoped Pointwise Classical
open Finset

/-- Under the two-degree hypothesis, any p-subgroup containing a first
coordinate of a failure surjects onto a nontrivial quotient of G. -/
theorem quotient_of_two {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (two : (Set.range (sd (G:=G))).ncard = 2)
    (A : Subgroup G) (hp : IsPGroup p A)
    (X Y : Subgroup G) (hx : X ≤ A)
    (fail : (X : Set G) * (Y : Set G) ≠ (Y : Set G) * (X : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ N ⊔ A = ⊤ := by
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨t,ht,_,htwo⟩ := two_values two
  obtain ⟨w,hw,hz,hs⟩ := weights t ht htwo
  refine forced_quotient A hp (fun U => 1 - w U) ?_ ?_ ?_
  · rw [hz ⊤ inferInstance, sub_zero]
  · intro g U
    rw [hw]
  · intro H h
    have he := (witness_iff H).mpr ⟨X,hx.trans h,Y,fail⟩
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_below, hs H he, sub_self]

end Rel
