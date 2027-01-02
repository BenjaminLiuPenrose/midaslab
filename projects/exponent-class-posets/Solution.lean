module
public import ExponentProof.Step
public import ExponentProof.Example

@[expose] public section
namespace ExpClasses

def Immediate (G : Type*) [Group G] (a b : ℕ) :=
  Compatible G a b ∧ a < b ∧
  ¬ ∃ d, a < d ∧ d < b ∧ Compatible G a d ∧ Compatible G d b

def Test (G : Type*) [Group G] :=
  ∀ a b c, Immediate G a b → Compatible G b c → Compatible G a c

theorem partial_iff (G : Type*) [Group G] [Finite G] : Partial G ↔ Test G := by
  constructor
  · intro h a b c he hb
    exact compatibility.mp (h.2.2 (compatibility.mpr he.1) (compatibility.mpr hb))
  intro h
  refine ⟨fun ha => ha.refl,fun ha hb => ha.antisymm hb,?_⟩
  intro a b c ab bc
  have key : ∀ n a b c : ℕ, b-a = n → Link G a b → Link G b c → Link G a c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b c en ha hb
      have le := Nat.le_of_dvd ha.right.pos ha.dvd
      rcases le.eq_or_lt with e|lt
      · exact e.symm ▸ hb
      by_cases mid : ∃ d, a < d ∧ d < b ∧ Compatible G a d ∧ Compatible G d b
      · obtain ⟨d,ad,db,he,hf⟩ := mid
        have dc := ih (b-d) (by omega) d b c rfl (compatibility.mpr hf) hb
        exact ih (d-a) (by omega) a d c rfl (compatibility.mpr he) dc
      · exact compatibility.mpr (h a b c ⟨compatibility.mp ha,lt,mid⟩ (compatibility.mp hb))
  exact key _ a b c rfl ab bc


theorem sharp_bound :
    (∀ G : Type, ∀ [Group G] [Finite G], weight (Monoid.exponent G) ≤ 4 → Partial G) ∧
    (∃ G : Type, ∃ _ : Group G, Finite G ∧ weight (Monoid.exponent G) = 5 ∧ ¬Partial G) := by
  refine ⟨fun _ _ _ => threshold, Sharp.E, inferInstance, inferInstance, ?_, Sharp.fails⟩
  rw [Sharp.expE]
  decide +kernel

theorem classification (G : Type*) [Group G] [Finite G] :
    (Partial G ↔ LocalTest G) ∧
    (IsLattice G ↔ Full G ∧ Closed G) ∧ (Meets G ↔ IsLattice G) :=
  ⟨local_iff G,lattice_iff G,meets_iff G⟩

end ExpClasses
