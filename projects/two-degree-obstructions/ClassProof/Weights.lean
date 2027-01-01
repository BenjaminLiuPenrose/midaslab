module

public import ClassProof.Score

@[expose] public section

namespace Rel

open scoped Pointwise Classical
open Finset

variable {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]

/-- A subgroup contains a first coordinate of a nonpermuting pair precisely
when its relative degree is different from one. -/
theorem witness_iff (H : Subgroup G) :
    sd H ≠ 1 ↔ ∃ X ≤ H, ∃ Y : Subgroup G,
      (X : Set G) * (Y : Set G) ≠ (Y : Set G) * (X : Set G) := by
  have nz : (∑ X ∈ below H, (bad X : ℚ)) ≠ 0 ↔ sd H ≠ 1 := by
    have a : (Nat.card (Subgroup H) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have b : (Nat.card (Subgroup G) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [complement]
    rw [ne_eq,mul_eq_zero,or_iff_left (mul_ne_zero a b),sub_eq_zero,eq_comm (a:=(1:ℚ))]
  rw [← nz]
  constructor
  · intro h
    by_contra! hn
    apply h
    apply sum_eq_zero
    intro X hx
    have z : bad X = 0 := by
      apply Nat.card_eq_zero.mpr
      left
      exact ⟨fun Y => Y.2 (hn X (mem_below.mp hx) Y.1)⟩
    simp [z]
  · rintro ⟨X,hX,Y,hY⟩
    apply ne_of_gt
    apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
    refine ⟨X,mem_below.mpr hX, Nat.cast_pos.mpr ?_⟩
    unfold bad
    let : Nonempty {Z : Subgroup G // (X : Set G) * (Z : Set G) ≠ (Z : Set G) * (X : Set G)} :=
      ⟨⟨Y,hY⟩⟩
    exact Nat.card_pos

theorem two_values (h : (Set.range (sd (G:=G))).ncard = 2) :
    ∃ t : ℚ, t ≠ 1 ∧ (∃ H : Subgroup G, sd H = t) ∧
      ∀ H : Subgroup G, sd H ≠ 1 → sd H = t := by
  have one : (1 : ℚ) ∈ Set.range (sd (G:=G)) := by
    refine ⟨⊥, by_contradiction fun he => ?_⟩
    obtain ⟨X,hX,Y,hY⟩ := (witness_iff ⊥).mp he
    have hx := le_bot_iff.mp hX
    subst X
    exact hY (Subgroup.set_mul_normal_comm _ _).symm
  obtain ⟨a,b,hab,hr⟩ := Set.ncard_eq_two.mp h
  rw [hr,Set.mem_insert_iff,Set.mem_singleton_iff] at one
  have all (H : Subgroup G) : sd H = a ∨ sd H = b := by
    have m : sd H ∈ Set.range (sd (G:=G)) := Set.mem_range_self _
    simpa only [hr,Set.mem_insert_iff,Set.mem_singleton_iff] using m
  have ma : a ∈ Set.range (sd (G:=G)) := hr.symm ▸ Set.mem_insert _ _
  have mb : b ∈ Set.range (sd (G:=G)) := by rw [hr]; simp
  rcases one with ha|hb
  · subst a
    exact ⟨b,hab.symm,mb,fun H hn => (all H).resolve_left hn⟩
  · subst b
    exact ⟨a,hab,ma,fun H hn => (all H).resolve_right hn⟩

omit [Finite G] in
/-- Integral sums over principal ideals force every individual weight to be integral. -/
theorem integral (f : Subgroup G → ℚ)
    (hyp : ∀ H : Subgroup G, ∃ z : ℤ, (z:ℚ) = ∑ X ∈ below H, f X)
    (H : Subgroup G) : ∃ z : ℤ, (z:ℚ) = f H := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    obtain ⟨n,hn⟩ := hyp H
    choose! w hw using ih
    refine ⟨n - ∑ X ∈ (below H).erase H, w X, ?_⟩
    rw [Int.cast_sub, Int.cast_sum, hn, ← sum_erase_add _ _ (mem_below.mpr (le_refl H))]
    have e : ∑ X ∈ (below H).erase H, ((w X:ℤ):ℚ) = ∑ X ∈ (below H).erase H, f X := by
      refine sum_congr rfl fun X hx => ?_
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      exact hw X (lt_of_le_of_ne (mem_below.mp hx) hne)
    rw [e,add_sub_cancel_left]

/-- Normalize by the common nonzero mean number of failures. -/
theorem weights (t : ℚ) (ht : t ≠ 1)
    (htwo : ∀ H : Subgroup G, sd H ≠ 1 → sd H = t) :
    ∃ w : Subgroup G → ℤ,
      (∀ g : G, ∀ X : Subgroup G, w (X.map (MulAut.conj g).toMonoidHom) = w X) ∧
      (∀ X : Subgroup G, X.Normal → w X = 0) ∧
      (∀ H : Subgroup G, sd H ≠ 1 → ∑ X ∈ below H, w X = (Nat.card (Subgroup H) : ℤ)) := by
  let c : ℚ := (1-t) * Nat.card (Subgroup G)
  have hc : c ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ht.symm) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let f (X : Subgroup G) : ℚ := bad X / c
  have calc_sum (H : Subgroup G) : ∑ X ∈ below H, f X =
      if sd H = 1 then 0 else (Nat.card (Subgroup H) : ℚ) := by
    unfold f
    rw [← sum_div, complement]
    split
    next he => rw [he,sub_self,zero_mul,zero_div]
    next he =>
      rw [htwo H he]
      apply (div_eq_iff hc).mpr
      unfold c
      ring
  have all (H : Subgroup G) : ∃ z : ℤ, (z:ℚ) = ∑ X ∈ below H, f X := by
    refine ⟨if sd H = 1 then 0 else Nat.card (Subgroup H), ?_⟩
    rw [calc_sum]
    split <;> simp
  choose w hw using integral f all
  refine ⟨w, ?_, ?_, ?_⟩
  · intro g X
    apply Int.cast_injective (α:=ℚ)
    rw [hw,hw]
    simp only [f,bad_conj]
  · intro X h
    apply Int.cast_injective (α:=ℚ)
    rw [hw]
    simp [f,bad_normal]
  · intro H h
    apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_sum,hw,calc_sum,h,ite_false,Int.cast_natCast]

end Rel
