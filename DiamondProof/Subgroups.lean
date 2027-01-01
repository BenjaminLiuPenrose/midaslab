module

public import Mathlib
public import DiamondProof.MaskCheck

@[expose] public section

/-!
# Order certificates for the complete subgroup lattices of two groups of order 64

Each table row is a mask of elements, with zero in position 0.
The finite checks prove closure and certify every one-step extension by
an element of order two modulo a listed subgroup. Any subgroup containing
a listed subgroup properly contains such an extension since 8 annihilates
the ambient group. Thus the table exhausts the actual subgroup lattice.
-/

namespace Diamonds

abbrev groupA := ZMod 4 × ZMod 4 × ZMod 4
abbrev groupB := ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2

namespace Cert

variable {G : Type} [AddCommGroup G] {add : ℕ → ℕ → ℕ} {table : List ℕ}

/-- Group elements numbered from 0 to 63 compatibly with the addition table. -/
structure Numbering (G : Type) [AddCommGroup G] (add : ℕ → ℕ → ℕ) where
  ix : G → ℕ
  lt : ∀ x, ix x < 64
  inj : Function.Injective ix
  onto : ∀ i, i < 64 → ∃ x, ix x = i
  zero : ix 0 = 0
  plus : ∀ x y, ix (x + y) = add (ix x) (ix y)
  exp : ∀ x : G, ((x + x) + (x + x)) + ((x + x) + (x + x)) = 0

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

/-- The two tests for each mask and index check closure under translation
by a member, or inclusion of the index-two extension in the table. -/
theorem check_spec (hc : check add table = true) (m : ℕ) (hm : m ∈ table) :
    (m < 2 ^ 64 ∧ m.testBit 0 = true) ∧
    ∀ i, i < 64 →
      (m.testBit i = true → ∀ j, j < 64 → m.testBit j = true → m.testBit (add i j) = true) ∧
      (m.testBit i = false → m.testBit (add i i) = true →
        m ||| carry (add i) (bits m) ∈ table) := by
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  refine ⟨ht.1, fun i hi => ?_⟩
  have hu := ht.2 i hi
  constructor
  · intro h j hj h'
    rw [ite_eq_left h] at hu
    exact List.all_eq_true.mp hu j (List.mem_filter.mpr ⟨List.mem_range.mpr hj, h'⟩)
  · intro h h'
    simpa [h, h'] using hu

variable (N : Numbering G add) (hc : check add table = true)

def decode (N : Numbering G add) (hc : check add table = true)
    (m : {m // m ∈ table}) : AddSubgroup G :=
  let bit (x : G) := m.val.testBit (N.ix x) = true
  have sum_mem : ∀ {x y : G}, bit x → bit y → bit (x + y) := by
    intro x y hx hy
    unfold bit
    rw [N.plus]
    exact ((check_spec hc m.val m.property).2 (N.ix x) (N.lt x)).1 hx _ (N.lt y) hy
  { carrier := {x | bit x}
    zero_mem' := by
      change bit 0
      unfold bit
      rw [N.zero]
      exact (check_spec hc m.val m.property).1.2
    add_mem' := sum_mem
    neg_mem' := by
      intro x hx
      have h2 := sum_mem (x := x) (y := x) hx hx
      have h4 := sum_mem h2 h2
      have he : -x = ((x + x) + (x + x)) + (x + x) + x := by
        apply neg_eq_iff_add_eq_zero.mpr
        simpa only [add_assoc] using N.exp x
      rw [he]
      exact sum_mem (sum_mem h4 h2) hx }

theorem mem_decode (m : {m // m ∈ table}) (x : G) :
    x ∈ decode N hc m ↔ m.val.testBit (N.ix x) = true := Iff.rfl

theorem decode_order (m n : {m // m ∈ table}) :
    decode N hc m ≤ decode N hc n ↔ m.val &&& n.val = m.val := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 64
    · obtain ⟨x, rfl⟩ := N.onto i hi
      cases hm : m.val.testBit (N.ix x) with
      | false => rfl
      | true =>
        have hn := (mem_decode N hc n x).mp (h ((mem_decode N hc m x).mpr hm))
        rw [hn]
        rfl
    · have hm : m.val < 2 ^ i := (check_spec hc _ m.property).1.1.trans_le
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
      rw [Nat.testBit_lt_two_pow hm]
      rfl
  · intro h x hx
    rw [mem_decode] at hx ⊢
    rw [← h, Nat.testBit_and] at hx
    exact (Bool.and_eq_true_iff.mp hx).2

theorem decode_inj : Function.Injective (decode N hc) := by
  intro m n h
  have h1 := (decode_order N hc m n).mp h.le
  have h2 := (decode_order N hc n m).mp h.ge
  exact Subtype.ext (h1.symm.trans ((Nat.and_comm _ _).trans h2))

theorem one_le (H : AddSubgroup G) :
    ∃ m, decode N hc m ≤ H := by
  have h1 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).1
  refine ⟨⟨1, h1⟩, ?_⟩
  intro x hx
  have h : (2^0 : ℕ).testBit (N.ix x) = true := hx
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  have he : x = 0 := N.inj (h.symm.trans N.zero.symm)
  exact he.symm ▸ H.zero_mem

/-- Any element of H whose double lies in the current row can be added
without leaving H or the certified table. -/
theorem adjoin {H : AddSubgroup G} {m : {m // m ∈ table}}
    (hl : decode N hc m ≤ H) (x : G) (hx : x ∈ H)
    (hd : x + x ∈ decode N hc m) :
    ∃ n, decode N hc m ≤ decode N hc n ∧ decode N hc n ≤ H ∧ x ∈ decode N hc n := by
  by_cases h : x ∈ decode N hc m
  · exact ⟨m, le_rfl, hl, h⟩
  rw [mem_decode, N.plus] at hd
  rw [mem_decode] at h
  have ext_mem := ((check_spec hc _ m.property).2 _ (N.lt x)).2 (Bool.eq_false_iff.mpr h) hd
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
    obtain ⟨z, rfl⟩ := N.onto j (List.mem_range.mp hj)
    have hz : x + z = y := N.inj ((N.plus x z).trans he)
    exact hz ▸ H.add_mem hx (hl ((mem_decode N hc m z).mpr hbit))
  · rw [mem_decode]
    simp only [Nat.testBit_or, Bool.or_eq_true, carry_spec]
    refine Or.inr ⟨N.ix 0, List.mem_filter.mpr ⟨List.mem_range.mpr (N.lt _), ?_⟩, ?_⟩
    · exact (mem_decode N hc m _).mp (decode N hc m).zero_mem
    · rw [← N.plus, add_zero]

theorem decode_surj : Function.Surjective (decode N hc) := by
  intro H
  let S := Set.range (decode N hc) ∩ Set.Iic H
  have hf : S.Finite := (Set.finite_range (decode N hc)).inter_of_left _
  obtain ⟨m₀, hm₀⟩ := one_le N hc H
  obtain ⟨M, ⟨⟨m, rfl⟩, hm⟩, hmax⟩ := hf.exists_maximal
    ⟨decode N hc m₀, ⟨m₀, rfl⟩, hm₀⟩
  have half {x : G} (hx : x ∈ H) (hd : x + x ∈ decode N hc m) : x ∈ decode N hc m := by
    obtain ⟨n, hn, hsub, hxm⟩ := adjoin N hc hm x hx hd
    exact hmax ⟨⟨n, rfl⟩, hsub⟩ hn hxm
  refine ⟨m, le_antisymm hm ?_⟩
  intro x hx
  have h2 := H.add_mem hx hx
  have h4 := H.add_mem h2 h2
  apply half hx
  apply half h2
  apply half h4
  rw [N.exp]
  exact (decode N hc m).zero_mem

include N hc in
theorem order_certificate :
    ∃ e : AddSubgroup G ≃ {m : ℕ // m ∈ table},
      ∀ x y, x ≤ y ↔ (e x).val &&& (e y).val = (e x).val := by
  let f := Equiv.ofBijective (decode N hc) ⟨decode_inj N hc, decode_surj N hc⟩
  refine ⟨f.symm, fun x y => ?_⟩
  have back (x : AddSubgroup G) : decode N hc (f.symm x) = x := f.apply_symm_apply x
  rw [← decode_order N hc, back, back]

def ixA (x : groupA) : ℕ := x.1.val + 4 * x.2.1.val + 16 * x.2.2.val
def ixB (x : groupB) : ℕ :=
  x.1.val + 8 * x.2.1.val + 16 * x.2.2.1.val + 32 * x.2.2.2.val

omit [AddCommGroup G] in
theorem onto64 [Fintype G] (hg : Fintype.card G = 64)
    (f : G → ℕ) (lt : ∀ x, f x < 64) (inj : Function.Injective f) :
    ∀ i, i < 64 → ∃ x, f x = i := by
  let g : G → Fin 64 := fun x => ⟨f x, lt x⟩
  have bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => inj (congrArg Fin.val h), by simpa using hg⟩
  intro i hi
  obtain ⟨x, h⟩ := bij.2 ⟨i, hi⟩
  exact ⟨x, congrArg Fin.val h⟩

theorem exp_of_digits (f : G → ℕ) (lt : ∀ x, f x < 64) (inj : Function.Injective f)
    (z : f 0 = 0) (plus : ∀ x y, f (x + y) = add (f x) (f y))
    (he : ∀ i : Fin 64, add (add (add i i) (add i i)) (add (add i i) (add i i)) = 0) :
    ∀ x : G, ((x + x) + (x + x)) + ((x + x) + (x + x)) = 0 := by
  intro x
  apply inj
  simp only [plus, z]
  exact he ⟨_, lt x⟩

def numberingA : Numbering groupA addA := by
  have lt (x : groupA) : ixA x < 64 := by
    have hx := x.1.val_lt
    have hy := x.2.1.val_lt
    have hz := x.2.2.val_lt
    unfold ixA
    omega
  have inj : Function.Injective ixA := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    have ha := a.val_lt
    have hb := b.val_lt
    have hc := c.val_lt
    have hd := d.val_lt
    have he := e.val_lt
    have hf := f.val_lt
    simp only [ixA] at h
    exact Prod.ext (ZMod.val_injective 4 (by dsimp; omega))
      (Prod.ext (ZMod.val_injective 4 (by dsimp; omega)) (ZMod.val_injective 4 (by dsimp; omega)))
  have z : ixA 0 = 0 := by simp [ixA]
  have digit0 (x : groupA) : ixA x % 4 = x.1.val := by
    have h0 := x.1.val_lt
    have h1 := x.2.1.val_lt
    have h2 := x.2.2.val_lt
    unfold ixA
    omega
  have digit1 (x : groupA) : ixA x / 4 % 4 = x.2.1.val := by
    have h0 := x.1.val_lt
    have h1 := x.2.1.val_lt
    have h2 := x.2.2.val_lt
    unfold ixA
    omega
  have digit2 (x : groupA) : ixA x / 16 = x.2.2.val := by
    have h0 := x.1.val_lt
    have h1 := x.2.1.val_lt
    have h2 := x.2.2.val_lt
    unfold ixA
    omega
  have plus (x y : groupA) : ixA (x + y) = addA (ixA x) (ixA y) := by
    unfold addA
    simp only [digit0, digit1, digit2]
    simp only [ixA, Prod.fst_add, Prod.snd_add, ZMod.val_add]
  exact ⟨ixA, lt, inj, onto64 (by simp [groupA]) ixA lt inj, z, plus,
    exp_of_digits ixA lt inj z plus (by decide +kernel)⟩

def numberingB : Numbering groupB addB := by
  have lt (x : groupB) : ixB x < 64 := by
    have hx := x.1.val_lt
    have hy := x.2.1.val_lt
    have hz := x.2.2.1.val_lt
    have hw := x.2.2.2.val_lt
    unfold ixB
    omega
  have inj : Function.Injective ixB := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ H
    have ha := a.val_lt
    have hb := b.val_lt
    have hc := c.val_lt
    have hd := d.val_lt
    have he := e.val_lt
    have hf := f.val_lt
    have hg := g.val_lt
    have hh := h.val_lt
    simp only [ixB] at H
    exact Prod.ext (ZMod.val_injective 8 (by dsimp; omega))
      (Prod.ext (ZMod.val_injective 2 (by dsimp; omega))
        (Prod.ext (ZMod.val_injective 2 (by dsimp; omega)) (ZMod.val_injective 2 (by dsimp; omega))))
  have z : ixB 0 = 0 := by simp [ixB]
  have digit0 (x : groupB) : ixB x % 8 = x.1.val := by
    have h0 := x.1.val_lt
    have h1 := x.2.1.val_lt
    have h2 := x.2.2.1.val_lt
    have h3 := x.2.2.2.val_lt
    unfold ixB
    omega
  have digit1 (x : groupB) : ixB x / 8 % 2 = x.2.1.val := by
    have h0 := x.1.val_lt
    have h1 := x.2.1.val_lt
    have h2 := x.2.2.1.val_lt
    have h3 := x.2.2.2.val_lt
    unfold ixB
    omega
  have digit2 (x : groupB) : ixB x / 16 % 2 = x.2.2.1.val := by
    have h0 := x.1.val_lt
    have h1 := x.2.1.val_lt
    have h2 := x.2.2.1.val_lt
    have h3 := x.2.2.2.val_lt
    unfold ixB
    omega
  have digit3 (x : groupB) : ixB x / 32 = x.2.2.2.val := by
    have h0 := x.1.val_lt
    have h1 := x.2.1.val_lt
    have h2 := x.2.2.1.val_lt
    have h3 := x.2.2.2.val_lt
    unfold ixB
    omega
  have plus (x y : groupB) : ixB (x + y) = addB (ixB x) (ixB y) := by
    unfold addB
    simp only [digit0, digit1, digit2, digit3]
    simp only [ixB, Prod.fst_add, Prod.snd_add, ZMod.val_add]
  exact ⟨ixB, lt, inj, onto64 (by simp [groupB]) ixB lt inj, z, plus,
    exp_of_digits ixB lt inj z plus (by decide +kernel)⟩

end Cert

theorem subgroupsA :
    ∃ e : AddSubgroup groupA ≃ {m : ℕ // m ∈ masksA},
      ∀ x y, x ≤ y ↔ (e x).val &&& (e y).val = (e x).val :=
  Cert.order_certificate Cert.numberingA Cert.checkA

theorem subgroupsB :
    ∃ e : AddSubgroup groupB ≃ {m : ℕ // m ∈ masksB},
      ∀ x y, x ≤ y ↔ (e x).val &&& (e y).val = (e x).val :=
  Cert.order_certificate Cert.numberingB Cert.checkB

end Diamonds
