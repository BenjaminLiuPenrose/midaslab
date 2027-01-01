module

public import CsdProof.Base

@[expose] public section

/-!
# The subgroup counts in the abelian factor

A bit in position a + 4b + 16c represents the element (a,b,c). The masks
below are certificates. The kernel checks subgroup closure and the availability
of every extension by an element of order two modulo the subgroup. Since the
ambient group has exponent four, these extensions reach every subgroup.
-/

namespace Csd
namespace Census

def masks : List ℕ := [
  1, 5, 15, 257, 1025, 1285, 2565, 3855, 4369, 9345, 16705, 21845, 33825,
  42405, 65535, 65537, 262145, 327685, 655365, 983055, 16777217, 16843009,
  17040385, 67108865, 67175425, 67371265, 83886085, 84215045, 84544005,
  167772165, 168102405, 168428805, 251658255, 252645135, 269484289, 286331153,
  336871745, 545260545, 562332705, 612443265, 1077936385, 1094795585,
  1145311505, 1347421445, 1431655765, 1515890085, 2149581825, 2166629505,
  2216789025, 2694841605, 2779096485, 2863289685, 4042264335, 4294967295]

def ix (x : A) : ℕ := x.toAdd.1.val + 4 * x.toAdd.2.1.val + 16 * x.toAdd.2.2.val

def add (i j : ℕ) : ℕ :=
  (i % 4 + j % 4) % 4 + 4 * ((i / 4 % 4 + j / 4 % 4) % 4) +
  16 * ((i / 16 + j / 16) % 2)

def bits (m : ℕ) : List ℕ := (List.range 32).filter m.testBit

def carry (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js => 2 ^ f j ||| carry f js

def check : Bool :=
  masks.all fun m =>
    decide (m < 2 ^ 32) && m.testBit 0 &&
    (List.range 32).all fun i =>
      if m.testBit i then (bits m).all (fun j => m.testBit (add i j))
      else if m.testBit (add i i) then masks.contains (m ||| carry (add i) (bits m))
      else true

def isActive (m : ℕ) := (bits m).any fun i => i % 2 == 1

def powers (i : ℕ) := [0, i, add i i, add (add i i) i]

def cyclic (m : ℕ) :=
  (List.range 32).any fun i =>
    (List.range 32).all fun j => m.testBit j == (powers i).contains j

section
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem checked : check = true := by decide +kernel
theorem nodup : masks.Nodup := by decide +kernel
theorem tally :
    masks.length = 54 ∧
    (masks.filter isActive).length = 27 ∧
    (masks.filter cyclic).length = 20 ∧
    (masks.filter (fun m => isActive m && cyclic m)).length = 8 := by decide +kernel

theorem ix_lt : ∀ x : A, ix x < 32 := by decide +kernel
theorem ix_inj : Function.Injective ix := by unfold Function.Injective; decide +kernel
theorem ix_one : ix 1 = 0 := by decide +kernel
theorem ix_mul : ∀ x y : A, ix (x*y) = add (ix x) (ix y) := by decide +kernel
theorem fourth : ∀ x : A, (x*x)*(x*x) = 1 := by decide +kernel
theorem odd_iff : ∀ x : A, odd x ↔ ix x % 2 = 1 := by unfold odd; decide +kernel
end

theorem onto (i : ℕ) (hi : i < 32) : ∃ x, ix x = i := by
  let f : A → Fin 32 := fun x => ⟨ix x, ix_lt x⟩
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => ix_inj (congrArg Fin.val h), by simp [A]⟩
  obtain ⟨x, h⟩ := hb.2 ⟨i, hi⟩
  exact ⟨x, congrArg Fin.val h⟩

theorem carry_spec (f : ℕ → ℕ) (js : List ℕ) (i : ℕ) :
    (carry f js).testBit i = true ↔ ∃ j ∈ js, f j = i := by
  induction js with
  | nil => simp [carry]
  | cons j js ih =>
    simp only [carry, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨j, .inl rfl, h⟩
      · exact ⟨k, .inr hk, h⟩
    · rintro ⟨k, rfl | hk, h⟩
      · exact .inl h
      · exact .inr ⟨k, hk, h⟩

abbrev Row := {m : ℕ // m ∈ masks}

theorem spec (m : Row) :
    (m.val < 2 ^ 32 ∧ m.val.testBit 0 = true) ∧
    ∀ i, i < 32 →
      (m.val.testBit i = true → ∀ j, j < 32 → m.val.testBit j = true →
        m.val.testBit (add i j) = true) ∧
      (m.val.testBit i = false → m.val.testBit (add i i) = true →
        m.val ||| carry (add i) (bits m.val) ∈ masks) := by
  have ht := List.all_eq_true.mp checked m.val m.property
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  refine ⟨ht.1, fun i hi => ?_⟩
  have hu := ht.2 i hi
  constructor
  · intro h j hj h'
    rw [ite_eq_left h] at hu
    exact List.all_eq_true.mp hu j (List.mem_filter.mpr ⟨List.mem_range.mpr hj, h'⟩)
  · intro h h'
    simpa [h,h'] using hu

def decode (m : Row) : Subgroup A :=
  let bit (x : A) := m.val.testBit (ix x) = true
  have mul_mem : ∀ {x y : A}, bit x → bit y → bit (x*y) := by
    intro x y hx hy
    unfold bit
    rw [ix_mul]
    exact ((spec m).2 (ix x) (ix_lt x)).1 hx _ (ix_lt y) hy
  { carrier := {x | bit x}
    one_mem' := by
      change bit 1
      unfold bit
      rw [ix_one]
      exact (spec m).1.2
    mul_mem' := mul_mem
    inv_mem' := by
      intro x hx
      have he : x⁻¹ = x*x*x := by
        apply inv_eq_iff_mul_eq_one.mpr
        simpa only [mul_assoc] using fourth x
      rw [he]
      exact mul_mem (mul_mem hx hx) hx }

theorem mem_decode (m : Row) (x : A) :
    x ∈ decode m ↔ m.val.testBit (ix x) = true := Iff.rfl

theorem decode_inj : Function.Injective decode := by
  intro m n h
  apply Subtype.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · obtain ⟨x,rfl⟩ := onto i hi
    apply Bool.eq_iff_iff.mpr
    rw [← mem_decode, ← mem_decode, h]
  · have hb (k : Row) : k.val < 2 ^ i := (spec k).1.1.trans_le
      (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
    rw [Nat.testBit_lt_two_pow (hb m), Nat.testBit_lt_two_pow (hb n)]

theorem one_le (H : Subgroup A) : ∃ m, decode m ≤ H := by
  refine ⟨⟨1, by decide⟩, ?_⟩
  intro x hx
  have h : (2^0 : ℕ).testBit (ix x) = true := hx
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  have he : x = 1 := ix_inj (h.symm.trans ix_one.symm)
  exact he.symm ▸ H.one_mem

/-- Extend a row by an element whose square is in the row. -/
theorem adjoin {H : Subgroup A} {m : Row}
    (hl : decode m ≤ H) (x : A) (hx : x ∈ H) (hd : x*x ∈ decode m) :
    ∃ n, decode m ≤ decode n ∧ decode n ≤ H ∧ x ∈ decode n := by
  by_cases h : x ∈ decode m
  · exact ⟨m, le_rfl, hl, h⟩
  rw [mem_decode, ix_mul] at hd
  rw [mem_decode] at h
  have ext_mem := ((spec m).2 _ (ix_lt x)).2 (Bool.eq_false_iff.mpr h) hd
  refine ⟨⟨_, ext_mem⟩, ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_decode] at hy ⊢
    simpa only [Nat.testBit_or, Bool.or_eq_true] using Or.inl hy
  · intro y hy
    rw [mem_decode] at hy
    simp only [Nat.testBit_or, Bool.or_eq_true, carry_spec] at hy
    rcases hy with hy | ⟨j, hj, he⟩
    · exact hl hy
    obtain ⟨hj, hbit⟩ := List.mem_filter.mp hj
    obtain ⟨z, rfl⟩ := onto j (List.mem_range.mp hj)
    have hz : x*z = y := ix_inj ((ix_mul x z).trans he)
    exact hz ▸ H.mul_mem hx (hl ((mem_decode m z).mpr hbit))
  · rw [mem_decode]
    simp only [Nat.testBit_or, Bool.or_eq_true, carry_spec]
    refine Or.inr ⟨ix 1, List.mem_filter.mpr ⟨List.mem_range.mpr (ix_lt _), ?_⟩, ?_⟩
    · exact (mem_decode m _).mp (decode m).one_mem
    · rw [← ix_mul, mul_one]

theorem decode_surj : Function.Surjective decode := by
  intro H
  let S := Set.range decode ∩ Set.Iic H
  have hf : S.Finite := (Set.finite_range decode).inter_of_left _
  obtain ⟨m₀,hm₀⟩ := one_le H
  obtain ⟨M, ⟨⟨m, rfl⟩, hm⟩, hmax⟩ := hf.exists_maximal
    ⟨decode m₀, ⟨m₀, rfl⟩, hm₀⟩
  have half {x : A} (hx : x ∈ H) (hd : x*x ∈ decode m) : x ∈ decode m := by
    obtain ⟨n, hn, hsub, hxm⟩ := adjoin hm x hx hd
    exact hmax ⟨⟨n, rfl⟩, hsub⟩ hn hxm
  refine ⟨m, le_antisymm hm ?_⟩
  intro x hx
  apply half hx
  apply half (H.mul_mem hx hx)
  rw [fourth]
  exact (decode m).one_mem

theorem active_iff (m : Row) : active (decode m) ↔ isActive m.val = true := by
  simp only [active, isActive, bits, List.any_eq_true, List.mem_filter, List.mem_range,
    beq_iff_eq, mem_decode, odd_iff]
  constructor
  · rintro ⟨x, hx, ho⟩
    exact ⟨ix x, ⟨ix_lt x, hx⟩, ho⟩
  · rintro ⟨i, ⟨hi, hm⟩, ho⟩
    obtain ⟨x,rfl⟩ := onto i hi
    exact ⟨x, hm, ho⟩

theorem powers_iff (x y : A) :
    (powers (ix x)).contains (ix y) = true ↔ y ∈ Subgroup.zpowers x := by
  have h0 : (0 : ℕ) = ix 1 := ix_one.symm
  simp only [List.contains_iff_mem, powers, List.mem_cons, List.not_mem_nil, or_false,
    ← ix_mul, h0, ix_inj.eq_iff]
  constructor
  · have hx := Subgroup.mem_zpowers x
    rintro (rfl | rfl | rfl | rfl)
    · exact (Subgroup.zpowers x).one_mem
    · exact hx
    · exact (Subgroup.zpowers x).mul_mem hx hx
    · exact (Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).mul_mem hx hx) hx
  · intro hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hy)
    have h4 : x ^ 4 = 1 := by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using fourth x
    have hb : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h4)
    have hk4 : k < 4 := (Finset.mem_range.mp hk).trans_le hb
    interval_cases k <;> simp [pow_succ]

theorem cyclic_iff (m : Row) : IsCyclic (decode m) ↔ cyclic m.val = true := by
  rw [Subgroup.isCyclic_iff_exists_zpowers_eq]
  simp only [cyclic, List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨ix x, ix_lt x, ?_⟩
    intro j hj
    obtain ⟨y,rfl⟩ := onto j hj
    apply Bool.eq_iff_iff.mpr
    rw [← mem_decode, powers_iff, hx]
  · rintro ⟨i,hi,h⟩
    obtain ⟨x,rfl⟩ := onto i hi
    refine ⟨x, ?_⟩
    ext y
    rw [← powers_iff, mem_decode, h (ix y) (ix_lt y)]

noncomputable def tableEquiv : Row ≃ Subgroup A :=
  Equiv.ofBijective decode ⟨decode_inj, decode_surj⟩

theorem count_filter (P : Subgroup A → Prop) (b : ℕ → Bool)
    (h : ∀ m : Row, P (decode m) ↔ b m.val = true) :
    Nat.card {B : Subgroup A // P B} = (masks.filter b).length := by
  let e : {m : Row // b m.val = true} ≃ {B : Subgroup A // P B} :=
    Equiv.subtypeEquiv tableEquiv (fun m => (h m).symm)
  let f : {m : Row // b m.val = true} ≃ ↥(masks.filter b).toFinset :=
    { toFun := fun m => ⟨m.val.val, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨m.val.property, m.property⟩)⟩
      invFun := fun m =>
        let hm := List.mem_filter.mp (List.mem_toFinset.mp m.property)
        ⟨⟨m.val, hm.1⟩,hm.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e.symm.trans f), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup.filter b)]

theorem count_all : Nat.card (Subgroup A) = masks.length := by
  let f : Row ≃ ↥masks.toFinset :=
    { toFun := fun m => ⟨m.val, List.mem_toFinset.mpr m.property⟩
      invFun := fun m => ⟨m.val, List.mem_toFinset.mp m.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (tableEquiv.symm.trans f), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup nodup]

end Census

open Census in
theorem counts :
    Nat.card (Subgroup A) = 54 ∧ Nat.card {B : Subgroup A // active B} = 27 ∧
    Nat.card {B : Subgroup A // IsCyclic B} = 20 ∧
    Nat.card {B : Subgroup A // active B ∧ IsCyclic B} = 8 := by
  rw [count_all, count_filter active isActive active_iff,
    count_filter (fun B => IsCyclic B) cyclic cyclic_iff,
    count_filter (fun B => active B ∧ IsCyclic B) (fun m => isActive m && cyclic m)
      (by intro m; simp only [active_iff, cyclic_iff, Bool.and_eq_true])]
  exact tally

end Csd
