module

public import MeasureProof.Lift
public import MeasureProof.Obstruction

@[expose] public section
open Subgroup

namespace CD

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]


variable {Q : Type*} [Group Q] [Finite Q] {B : Subgroup G} [Finite G]
local notation "C" => centralizer (B : Set G)

lemma root_condition (hb : B ≤ C)
    {f : C →* Q} (hf : Function.Surjective f) (hk : f.ker = B.subgroupOf C)
    {z : G} (hz : z ∈ center G) (ho : orderOf z = p) (hmiss : z ∉ B)
    (hm : ∀ D : Subgroup G, B < D → D ≤ centralizer (D : Set G) → z ∈ D) :
    Roots Q p ∧ Nontrivial Q := by
  let w : C := ⟨z,center_le_centralizer _ hz⟩
  have nw : f w ≠ 1 := by
    intro he
    have := MonoidHom.mem_ker.mpr he
    rw [hk] at this
    exact hmiss this
  have ow : orderOf (f w) = p := pgen (by
    rw [← map_pow, ← ho, ← show orderOf w = orderOf z from (Subgroup.orderOf_coe w).symm,
      pow_orderOf_eq_one, map_one]) nw
  have eq (x : Q) (hx : x ^ p = 1) (nx : x ≠ 1) : zpowers (f w) = zpowers x := by
    have lt : B < up f (zpowers x) := lt_of_le_not_ge (up_le hk hb _) (fun e => (not_le.mpr (by
      rw [card_up hf hk hb, Nat.card_zpowers,pgen hx nx]
      exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt)) (card_le_of_le e))
    apply eq_of_le_of_card_ge
    · exact zpowers_le.mpr ((mem_up f _ w).mp (hm _ lt (up_ab hf hk x)))
    · rw [Nat.card_zpowers,Nat.card_zpowers,ow,pgen hx nx]
  refine ⟨?_,⟨f w,1,nw⟩⟩
  intro a b ha hpb nb
  by_cases na : a = 1
  · rw [na]; exact one_mem _
  rw [← eq b hpb nb, eq a ha na]
  exact mem_zpowers _

lemma quotient_odd (hb : B ≤ C)
    {f : C →* Q} (hf : Function.Surjective f) (hk : f.ker = B.subgroupOf C)
    (pg : IsPGroup p Q) (h : Roots Q p) [Nontrivial Q]
    (eq : Nat.card B * Nat.card C = Nat.card G)
    (hl : ∀ D : Subgroup G, Nat.card G ≤ measure D ∧ measure D ≤ p * Nat.card G)
    {n : ℕ} (hn : Nat.card Q = p^n) : Odd n := by
  have ec : Nat.card C = Nat.card B * Nat.card Q := by
    have e := f.ker.card_mul_index.symm
    rw [index_ker, MonoidHom.range_eq_top.mpr hf, card_top,hk,
      Nat.card_congr (subgroupOfEquivOfLe hb).toEquiv] at e
    exact e
  have bp : 0 < Nat.card B * Nat.card B := Nat.mul_pos Nat.card_pos Nat.card_pos
  have np : 0 < n := Nat.pos_of_ne_zero (by
    intro e
    rw [e,pow_zero] at hn
    exact not_subsingleton _ (Nat.card_eq_one_iff_unique.mp hn).1)
  apply obstruction pg h _ _ _ hn np
  · intro x
    have e := (hl (up f (zpowers x))).1.trans
      (Nat.mul_le_mul_left _ (card_le_of_le (up_cen hf hk hb x)))
    rw [card_up hf hk hb,card_up hf hk hb,Nat.card_zpowers,← eq,ec] at e
    apply Nat.le_of_mul_le_mul_left _ bp
    convert e using 1 <;> ring
  · intro x
    have e := (Nat.mul_le_mul_left _ (card_le_of_le (up_ab hf hk x))).trans
      (hl (up f (zpowers x))).2
    rw [card_up hf hk hb,Nat.card_zpowers,← eq,ec] at e
    apply Nat.le_of_mul_le_mul_left _ bp
    convert e using 1 <;> ring
  · intro y hy ny cy
    have cl : C ≤ centralizer (up f (zpowers y) : Set G) := by
      intro t ht
      let a : C := ⟨t,ht⟩
      apply mem_centralizer_iff.mpr
      rintro _ ⟨b,hb',rfl⟩
      change f b ∈ zpowers y at hb'
      have cc : Commute b a := by
        by_cases ha : f a ^ p = 1
        · have ha' := zpowers_le_of_mem ((zpowers y).pow_mem (mem_zpowers y) p)
            (h _ _ ha hy ny)
          exact commute_of_cyclic (hk.le.trans ker_central) hf hb' ha'
        · have ha' := contains h pg hy ha (show Commute (f a) y from mem_center_iff.mp cy _)
          exact commute_of_cyclic (hk.le.trans ker_central) hf
            (zpowers_le_of_mem ha' hb') (mem_zpowers _)
      exact congrArg Subtype.val cc.eq
    have e := (Nat.mul_le_mul_left _ (card_le_of_le cl)).trans (hl (up f (zpowers y))).2
    rw [card_up hf hk hb,Nat.card_zpowers,square_order hy ny pg,← eq,
      ← mul_assoc, mul_comm p (Nat.card B)] at e
    have a := Nat.le_of_mul_le_mul_right e Nat.card_pos
    have b := Nat.le_of_mul_le_mul_left a Nat.card_pos
    exact (show p < p^2 by simpa only [pow_one] using
      (Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr (show 1 < 2 by decide)).not_ge b

end CD
