module
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.Group

@[expose] public section
namespace TwoIntervals
open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] {X Y Z M N P : Subgroup G}

/-- The order on classes, pulled back to subgroups. -/
def Below (X Y : Subgroup G) : Prop :=
  ∃ g : G, ∀ x ∈ X, g * x * g⁻¹ ∈ Y

def Covers (M N : Subgroup G) : Prop :=
  ∀ X : Subgroup G, Below X M ∨ Below N X

def InClass (G : Type*) [Group G] : Prop :=
  ∃ M N : Subgroup G, M ≠ ⊥ ∧ M ≠ ⊤ ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ Covers M N

theorem of_le (h : X ≤ Y) : Below X Y :=
  ⟨1, fun x hx => by simpa using h hx⟩

theorem Below.trans (h : Below X Y) (k : Below Y Z) : Below X Z := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨f * g, fun x hx => ?_⟩
  simpa only [mul_inv_rev, mul_assoc] using hf _ (hg x hx)

theorem below_iff : Below X Y ↔ ∃ z : G ⧸ Y, X ≤ stabilizer G z := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(↑(g⁻¹) : G ⧸ Y), fun x hx => mem_stabilizer_iff.mpr ?_⟩
    symm
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simpa only [smul_eq_mul, inv_inv, mul_assoc] using hg x hx
  · rintro ⟨z, hz⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨g⁻¹, fun x hx => ?_⟩
    have he := (mem_stabilizer_iff.mp (hz hx)).symm
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at he
    simpa only [smul_eq_mul, inv_inv, mul_assoc] using he

variable {p : ℕ} [Fact p.Prime]

theorem stabilize_forces (hn : IsPGroup p N) {T : Set (G ⧸ P)}
    (ht : ¬ p ∣ Nat.card T) (h : Below N (stabilizer G T)) : Below N P := by
  obtain ⟨g, hg⟩ := h
  let f := (MulAut.conj g).toMonoidHom.comp N.subtype
  have hf (x : N) : f x • T = T := mem_stabilizer_iff.mp (hg x x.property)
  let act : MulAction N T :=
    { smul := fun x t => ⟨f x • t.val, by
        have hm := Set.smul_mem_smul_set (a := f x) t.property
        rwa [hf] at hm⟩
      one_smul := fun t => Subtype.ext (show f 1 • t.val = t.val by rw [map_one, one_smul])
      mul_smul := fun x y t => Subtype.ext
        (show f (x * y) • t.val = f x • f y • t.val by rw [map_mul, mul_smul]) }
  obtain ⟨t, hfix⟩ := hn.nonempty_fixed_point_of_prime_not_dvd_card T ht
  refine below_iff.mpr ⟨g⁻¹ • t.val, fun x hx => mem_stabilizer_iff.mpr ?_⟩
  have he : (g * x * g⁻¹) • t.val = t.val :=
    congrArg Subtype.val (mem_fixedPoints.mp hfix ⟨x, hx⟩)
  calc
    _ = g⁻¹ • ((g * x * g⁻¹) • t.val) := by simp only [← mul_smul]; congr 1; group
    _ = _ := by rw [he]

end TwoIntervals
