module

public import Mathlib
public import DiamondProof.DiamondCheck

@[expose] public section

/-! Translate between an abstract lattice and the two packed sets of bounds. -/
namespace Diamonds

variable {L : Type*} [Lattice L]

def Span (a b c : L) : Prop :=
  a ⊓ b = a ⊓ c ∧ a ⊓ b = b ⊓ c ∧ a ⊔ b = a ⊔ c ∧ a ⊔ b = b ⊔ c

def Full (a b c : L) : Prop :=
  ∀ w, a ⊓ b ≤ w → w ≤ a ⊔ b →
    w = a ⊓ b ∨ w = a ⊔ b ∨ w = a ∨ w = b ∨ w = c

/-- The middle elements of a diamond. If requested, require the interval to
    have no further elements, so this is a convex diamond. -/
def Good (want : Bool) (a b c : L) : Prop :=
  Span a b c ∧ (want = true → Full a b c)

open scoped Classical in
def HasDiamond (want : Bool) (s : Finset L) : Prop :=
  ∃ a b c, s = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Good want a b c

/-- Count unordered triples of distinct middle elements. -/
noncomputable def number (L : Type*) [Lattice L] (want : Bool) : ℕ :=
  Nat.card {s : Finset L // HasDiamond want s}

noncomputable def dm (L : Type*) [Lattice L] : ℕ := number L false
noncomputable def convexDiamonds (L : Type*) [Lattice L] : ℕ := number L true

namespace Count

private theorem pack_bit (xs : List ℕ) (p : ℕ → Bool) (i : ℕ) :
    (pack p xs).testBit i = (xs[i]?.map p).getD false := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons a xs ih =>
    cases i with
    | zero =>
      rw [pack, Nat.testBit_or, Nat.testBit_shiftLeft]
      cases h : p a <;> simp [h]
    | succ i =>
      rw [pack, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hh : (1 : ℕ).testBit (i+1) = false := by
        rw [Nat.testBit_succ]; simp
      cases h : p a <;> simp [ih, hh]

private theorem pack_and (xs : List ℕ) (p q : ℕ → Bool) :
    pack p xs &&& pack q xs = pack (fun t => p t && q t) xs := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, pack_bit, pack_bit, pack_bit]
  cases xs[i]? <;> simp

private theorem pack_iff (xs : List ℕ) (p q : ℕ → Bool) :
    pack p xs = pack q xs ↔ ∀ x ∈ xs, p x = q x := by
  constructor
  · intro h x hx
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
    have ht := congrArg (fun n : ℕ => n.testBit i) h
    simpa [pack_bit, hi] using ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [pack_bit, pack_bit]
    cases hi : xs[i]? with
    | none => rfl
    | some a => simpa using h a (List.mem_iff_getElem?.mpr ⟨i,hi⟩)

variable {l : List ℕ}

/-- The only input needed about a subgroup encoding is its order isomorphism. -/
structure Table (L : Type*) [Lattice L] (l : List ℕ) where
  e : L ≃ {m : ℕ // m ∈ l}
  le : ∀ a b, a ≤ b ↔ ((e a).val &&& (e b).val = (e a).val)

namespace Table
variable (t : Table L l)

def name : L ↪ ℕ := ⟨fun a => (t.e a).val, fun _ _ h => t.e.injective (Subtype.ext h)⟩
def rep (a : L) := row l (t.name a)

theorem mem_name (a : L) : t.name a ∈ l := (t.e a).property

theorem rep_mem (a : L) : t.rep a ∈ rows l :=
  List.mem_map.mpr ⟨t.name a, t.mem_name a, rfl⟩

theorem onto {r : Row} (hr : r ∈ rows l) : ∃ a, t.rep a = r := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,ha⟩ := t.e.surjective ⟨m,hm⟩
  exact ⟨a, congrArg (row l) (congrArg Subtype.val ha)⟩

theorem named {m : ℕ} (hm : m ∈ l) : ∃ a, t.name a = m := by
  obtain ⟨a,ha⟩ := t.e.surjective ⟨m,hm⟩
  exact ⟨a, congrArg Subtype.val ha⟩

@[simp] theorem rep_m (a : L) : (t.rep a).m = t.name a := rfl
@[simp] theorem names (a b : L) : sub (t.name a) (t.name b) = true ↔ a ≤ b := by
  rw [sub, beq_iff_eq]; exact (t.le a b).symm

theorem dn_inf (a b : L) : (t.rep a).dn &&& (t.rep b).dn = (t.rep (a ⊓ b)).dn := by
  simp only [rep, row, pack_and, pack_iff]
  intro x hx
  obtain ⟨w,rfl⟩ := t.named hx
  exact Bool.eq_iff_iff.mpr (by simp [le_inf_iff])

theorem up_sup (a b : L) : (t.rep a).up &&& (t.rep b).up = (t.rep (a ⊔ b)).up := by
  simp only [rep, row, pack_and, pack_iff]
  intro x hx
  obtain ⟨w,rfl⟩ := t.named hx
  exact Bool.eq_iff_iff.mpr (by simp [sup_le_iff])

@[simp] theorem dn_eq (a b : L) : (t.rep a).dn = (t.rep b).dn ↔ a = b := by
  refine ⟨fun h => le_antisymm ?_ ?_, fun h => h ▸ rfl⟩
  · exact (t.names a b).mp ((pack_iff _ _ _).mp h (t.name a) (t.mem_name a) ▸
      (t.names a a).mpr le_rfl)
  · exact (t.names b a).mp ((pack_iff _ _ _).mp h.symm (t.name b) (t.mem_name b) ▸
      (t.names b b).mpr le_rfl)

@[simp] theorem up_eq (a b : L) : (t.rep a).up = (t.rep b).up ↔ a = b := by
  refine ⟨fun h => le_antisymm ?_ ?_, fun h => h ▸ rfl⟩
  · exact (t.names a b).mp ((pack_iff _ _ _).mp h.symm (t.name b) (t.mem_name b) ▸
      (t.names b b).mpr le_rfl)
  · exact (t.names b a).mp ((pack_iff _ _ _).mp h (t.name a) (t.mem_name a) ▸
      (t.names a a).mpr le_rfl)

@[simp] theorem dn_sub (a b : L) : sub (t.rep a).dn (t.rep b).dn = true ↔ a ≤ b := by
  rw [sub, beq_iff_eq, t.dn_inf, t.dn_eq, inf_eq_left]

@[simp] theorem up_sub (a b : L) : sub (t.rep a).up (t.rep b).up = true ↔ b ≤ a := by
  rw [sub, beq_iff_eq, t.up_sup, t.up_eq, sup_eq_left]

theorem valid_iff (a b c : L) : valid (t.rep a) (t.rep b) (t.rep c) = true ↔ Span a b c := by
  simp [valid, t.dn_inf, t.up_sup, Span, and_assoc]

theorem tight_iff (a b c : L) :
    tight (rows l) (t.rep a) (t.rep b) (t.rep c) = true ↔ Full a b c := by
  simp only [tight, List.all_eq_true, t.dn_inf, t.up_sup]
  constructor
  · intro h w
    specialize h (t.rep w) (t.rep_mem w)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_iff_eq, t.rep_m, t.dn_eq, t.up_eq, t.name.injective.eq_iff] at h
    have h₁ := t.dn_sub (a ⊓ b) w
    have h₂ := t.up_sub (a ⊔ b) w
    grind
  · intro h w hw
    obtain ⟨u,rfl⟩ := t.onto hw
    specialize h u
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_iff_eq, t.rep_m, t.dn_eq, t.up_eq, t.name.injective.eq_iff]
    have h₁ := t.dn_sub (a ⊓ b) u
    have h₂ := t.up_sub (a ⊔ b) u
    grind

end Table
end Count
end Diamonds
