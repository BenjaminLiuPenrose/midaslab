module

public import Mathlib

/-!
# Every rational number in (0,1] is a cyclicity degree

The cyclicity degree of a finite group is the proportion of its subgroups that are cyclic. Every
rational number in (0,1] is the cyclicity degree of some finite group. Consequently every point
of [0,1] is a limit of such values. The density statement was already known. Exact attainment
answers a question of Tărnăuceanu and Tóth (2015).

Source of the question: Cyclicity degrees of finite groups, Marius Tărnăuceanu, László Tóth,
https://doi.org/10.1007/s10474-015-0480-2

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
open Subgroup ArithmeticFunction
namespace CycReal

/-- The number of cyclic subgroups of `G`. -/
noncomputable def cyc (G : Type*) [Group G] : ℕ := Nat.card {H : Subgroup G // IsCyclic H}
end CycReal
end

section
open ArithmeticFunction Filter Topology
namespace CycReal

/-- The cyclicity degree: the proportion of subgroups of `G` that are cyclic. -/
noncomputable def degree (G : Type*) [Group G] : ℚ :=
  (cyc G : ℚ) / Nat.card (Subgroup G)

/-- Every reduced fraction strictly between zero and one is the cyclicity degree of a finite
group, stated by cross multiplication. -/
theorem fraction {r s : ℕ} (hr : 0 < r) (lt : r < s) (co : r.Coprime s) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), s * cyc G = r * Nat.card (Subgroup G) := by
  sorry

/-- Tărnăuceanu and Tóth (2015), Section 5. Every rational number in `(0,1]` is the cyclicity
degree of a finite group. -/
theorem rational (q : ℚ) (hq : 0 < q) (h1 : q ≤ 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), degree G = q := by
  sorry

/-- Every point of the unit interval is a limit of cyclicity degrees. This was known before and
follows here from exact attainment. -/
theorem density (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (_ : ∀ n, Finite (G n)),
      Tendsto (fun n => (degree (G n) : ℝ)) atTop (𝓝 x) := by
  sorry
end CycReal
end
