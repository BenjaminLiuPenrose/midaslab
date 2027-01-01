module

public import Mathlib

@[expose] public section

/-! The graphs of linear endomorphisms give the matching leading coefficient. -/

namespace Overgroups

/-- An elementary abelian group on two copies of an m-dimensional binary space. -/
abbrev SharpGroup (m : ℕ) :=
  Multiplicative ((Fin m → ZMod 2) × (Fin m → ZMod 2))

/-- There are at least as many subgroups as binary matrices of size m by m. -/
theorem sharp_example (m : ℕ) :
    Nat.card (SharpGroup m) = 2 ^ (2 * m) ∧
    2 ^ (m ^ 2) ≤ Nat.card (Set.Ici (⊥ : Subgroup (SharpGroup m))) := by
  constructor
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod, ← pow_add, two_mul]
  · let V := Fin m → ZMod 2
    let graph : (V →ₗ[ZMod 2] V) → Set.Ici (⊥ : Subgroup (SharpGroup m)) :=
      fun f => ⟨f.graph.toAddSubgroup.toSubgroup, Set.mem_Ici.mpr bot_le⟩
    have hg : Function.Injective graph := by
      intro f g h
      apply LinearMap.ext
      intro x
      have hm : Multiplicative.ofAdd (x, f x) ∈ (graph f).val := rfl
      rw [h] at hm
      exact hm
    have hd : Module.finrank (ZMod 2) V = m := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have he : Nat.card (V →ₗ[ZMod 2] V) = 2 ^ (m ^ 2) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Module.finrank_linearMap,
        Nat.card_zmod, hd, pow_two]
    rw [← he]
    exact Nat.card_le_card_of_injective graph hg

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The fourth power of the interval count dominates the index raised to Ω. -/
theorem sharp_quarter (m : ℕ) :
    let H : Subgroup (SharpGroup m) := ⊥
    H.index ^ Ω H.index ≤ Nat.card (Set.Ici H) ^ 4 := by
  obtain ⟨hg, hs⟩ := sharp_example m
  refine le_trans ?_ (Nat.pow_le_pow_left hs 4)
  rw [Subgroup.index_bot, hg, cardFactors_apply_prime_pow Nat.prime_two,
    ← pow_mul, ← pow_mul]
  exact le_of_eq (congrArg (fun k : ℕ => 2 ^ k) (by ring))

end Overgroups
