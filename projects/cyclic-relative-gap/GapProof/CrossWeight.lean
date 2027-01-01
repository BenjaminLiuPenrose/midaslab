module

public import GapProof.CrossCard

@[expose] public section

namespace Gap.Cross

open Subgroup Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] [Finite G] {C A B H : Subgroup G}

/-- In a cyclic group, all subgroups of index divisible by r lie in
the unique subgroup of index r. -/
theorem cover (hc : IsCyclic C) (ne : C ≠ ⊥) {r : ℕ} (hr : r.Prime) :
    ∃ A < C, ∀ X ≤ C, r ∣ X.relIndex C → X ≤ A := by
  by_cases h : r ∣ Nat.card C
  · obtain ⟨c,rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).mp hc
    rw [Nat.card_zpowers] at h
    have le : zpowers (c^r) ≤ zpowers c :=
      zpowers_le.mpr ((zpowers c).pow_mem (mem_zpowers c) r)
    refine ⟨_,lt_of_le_of_ne le ?_,fun X hx hd => cyclic_le hc hx le ?_⟩
    · intro e
      have k := congrArg (fun K : Subgroup G => Nat.card K) e
      change Nat.card (zpowers (c^r)) = Nat.card (zpowers c) at k
      rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow_of_dvd hr.ne_zero h] at k
      exact (Nat.div_lt_self (orderOf_pos c) hr.one_lt).ne k
    · rw [Nat.card_zpowers, orderOf_pow_of_dvd hr.ne_zero h, Nat.dvd_div_iff_mul_dvd h,
        ← Nat.card_zpowers, ← relIndex_mul_card X (zpowers c), inf_of_le_left hx]
      exact Nat.mul_dvd_mul_right hd _
  · exact ⟨⊥, bot_lt_iff_ne_bot.mpr ne, fun X _ hd => False.elim (h (hd.trans
      (relIndex_dvd_card X C)))⟩

theorem coatom_p {q : ℕ} [hq : Fact q.Prime] (hc : IsCyclic C)
    (hg : IsPGroup q C) (ne : C ≠ ⊥) : ∃ A < C, ∀ X < C, X ≤ A := by
  obtain ⟨A,ha,ht⟩ := cover hc ne hq.out
  refine ⟨A,ha,fun X hx => ht X hx.le ?_⟩
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (mt relIndex_eq_one.mp hx.not_ge)
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hg
  have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq.out).mp
    (hr.dvd_of_dvd_pow (hk ▸ hd.trans (relIndex_dvd_card X C)))
  exact he ▸ hd

variable [Fintype (Subgroup G)] {w : Subgroup G → ℚ}

omit [Finite G] in
theorem D_good (hw : Rules w) (ha : AllGood H) : D w H = (cyc H).card := by
  unfold D
  calc
    _ = ∑ _x ∈ cyc H, (1 : ℚ) := by
      refine sum_congr rfl fun X hX => ?_
      obtain ⟨h,hc⟩ := mem_cyc.mp hX
      rw [hw.good X hc (ha X h hc), sub_zero]
    _ = _ := by simp

omit [Finite G] in
theorem D_nonneg (hw : Rules w) (H : Subgroup G) : 0 ≤ D w H := by
  by_cases hg : AllGood H
  · rw [D_good hw hg]; positivity
  · rw [hw.total H hg]

omit [Finite G] in
private theorem D_ge_of_good (hw : Rules w) (ha : AllGood A) (hb : B ≤ A) :
    D w B ≤ D w A := by
  have hi : AllGood B := fun X hx => ha X (hx.trans hb)
  rw [D_good hw hi,D_good hw ha,Nat.cast_le]
  apply card_le_card
  intro x hx
  obtain ⟨h,hc⟩ := mem_cyc.mp hx
  exact mem_cyc.mpr ⟨h.trans hb,hc⟩

omit [Finite G] in
private theorem two_cover (hw : Rules w) (hc : IsCyclic C) (bad : ¬ Good C)
    (a : A < C) (b : B < C) (cov : ∀ X < C, X ≤ A ∨ X ≤ B) :
    1 ≤ w C := by
  have un : cyc A ∪ cyc B = (cyc C).erase C := by
    ext X
    simp only [mem_union,mem_cyc,mem_erase]
    constructor
    · rintro (⟨hx,h⟩|⟨hx,h⟩)
      · exact ⟨(lt_of_le_of_lt hx a).ne,hx.trans a.le,h⟩
      · exact ⟨(lt_of_le_of_lt hx b).ne,hx.trans b.le,h⟩
    · rintro ⟨hn,hx,h⟩
      exact (cov X (lt_of_le_of_ne hx hn)).imp (fun e => ⟨e,h⟩) (fun e => ⟨e,h⟩)
  have inter : cyc A ∩ cyc B = cyc (A ⊓ B) := by
    ext X
    simp only [mem_inter,mem_cyc,le_inf_iff]
    tauto
  have eq : D w C - (1 - w C) + D w (A ⊓ B) = D w A + D w B := by
    unfold D
    rw [← sum_union_inter,un,inter,sum_erase_eq_sub (mem_cyc.mpr ⟨le_rfl,hc⟩)]
  rw [hw.total C (fun h => bad (h C le_rfl hc))] at eq
  by_cases hA : AllGood A
  · linarith [D_ge_of_good hw hA (inf_le_left (b:=B)),D_nonneg hw B]
  by_cases hB : AllGood B
  · linarith [D_ge_of_good hw hB (inf_le_right (a:=A)),D_nonneg hw A]
  rw [hw.total A hA,hw.total B hB] at eq
  by_cases hI : AllGood (A ⊓ B)
  · rw [D_good hw hI] at eq
    have hi : 1 ≤ (cyc (A ⊓ B)).card := card_pos.mpr ⟨⊥,mem_cyc.mpr ⟨bot_le,inferInstance⟩⟩
    have hi' : (1:ℚ) ≤ (cyc (A ⊓ B)).card := by exact_mod_cast hi
    linarith [hw.bad C hc bad]
  · rw [hw.total _ hI] at eq
    linarith

/-- A bad cyclic subgroup with at most two prime divisors has weight at least one. -/
theorem weight_ge (hw : Rules w) (hc : IsCyclic C) (bad : ¬ Good C)
    {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : Nat.card C ∣ p^i*q^j) :
    1 ≤ w C := by
  have ne : C ≠ ⊥ := by
    rintro rfl
    apply bad
    exact fun Y _ => by simp [Perm]
  obtain ⟨A,a,hA⟩ := cover hc ne hp
  obtain ⟨B,b,hB⟩ := cover hc ne hq
  refine two_cover hw hc bad a b fun X hx => ?_
  obtain ⟨r,hr,hrx⟩ := Nat.exists_prime_and_dvd (mt relIndex_eq_one.mp hx.not_ge)
  rcases hr.dvd_mul.mp (hrx.trans ((relIndex_dvd_card X C).trans hd)) with h|h
  · exact Or.inl (hA X hx.le ((Nat.prime_dvd_prime_iff_eq hr hp).mp
        (hr.dvd_of_dvd_pow h) ▸ hrx))
  · exact Or.inr (hB X hx.le ((Nat.prime_dvd_prime_iff_eq hr hq).mp
        (hr.dvd_of_dvd_pow h) ▸ hrx))

end Gap.Cross
