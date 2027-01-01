module

public import Overgroups.Solvable

@[expose] public section

/-!
# Applying a generation bound to a minimally transitive action

Every subgroup meeting all cosets of the point stabilizer is transitive.
Minimal transitivity therefore forces that subgroup to be the entire group.
-/

namespace Overgroups
open Subgroup

theorem at_stabilizer {X : Type} [Finite X] [Nonempty X] (M : Subgroup (Equiv.Perm X))
    (hm : Minimal TransitiveOn M) (b : ℕ) (hb : ∀ p, (Nat.card X).factorization p ≤ b)
    (gen : ∀ H : Subgroup M,
      (∀ U : Subgroup M, (⊥ : Subgroup M) ≤ U →
        (∀ g : M, ∃ x ∈ H, g * x⁻¹ ∈ U) → U = ⊤) →
      (∀ p, H.index.factorization p ≤ b) →
      ∃ g : Fin (b+1) → M, Relative ⊥ ⊤ g) :
    ∃ g : Fin (b+1) → Equiv.Perm X, Subgroup.closure (Set.range g) = M := by
  let : MulAction.IsPretransitive M X := ⟨fun x y => by
    obtain ⟨σ, hσ, he⟩ := hm.1 x y
    exact ⟨⟨σ, hσ⟩, he⟩⟩
  let z : X := Classical.arbitrary X
  let H := MulAction.stabilizer M z
  have hstab : ∀ U : Subgroup M, (⊥ : Subgroup M) ≤ U →
      (∀ g : M, ∃ x ∈ H, g * x⁻¹ ∈ U) → U = ⊤ := by
    intro U _ hcover
    have horb (x : X) : ∃ u ∈ U, u • z = x := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M z x
      obtain ⟨k, hk, hu⟩ := hcover g
      have hk' : k⁻¹ • z = z := MulAction.mem_stabilizer_iff.mp (H.inv_mem hk)
      exact ⟨g * k⁻¹, hu, by rw [mul_smul, hk', hg]⟩
    have htrans : TransitiveOn (U.map M.subtype) := by
      intro x y
      obtain ⟨u, hu, hx⟩ := horb x
      obtain ⟨v, hv, hy⟩ := horb y
      refine ⟨M.subtype (v * u⁻¹), ⟨v * u⁻¹, U.mul_mem hv (U.inv_mem hu), rfl⟩, ?_⟩
      change (v * u⁻¹) • x = y
      rw [mul_smul, ← hx, inv_smul_smul, hy]
    apply map_injective M.subtype_injective
    rw [Subgroup.map_top, range_subtype]
    exact le_antisymm (map_subtype_le _) (hm.2 htrans (map_subtype_le _))
  have he : H.index = Nat.card X := MulAction.index_stabilizer_of_transitive M z
  obtain ⟨g, hg⟩ := gen H hstab (by rw [he]; exact hb)
  let f : Fin (b+1) → Equiv.Perm X := fun i => g i
  refine ⟨f, le_antisymm ((closure_le M).mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (g i).property
  · let V := closure (Set.range f)
    have hv : (⊤ : Subgroup M) ≤ V.subgroupOf M :=
      hg.2 _ bot_le (fun i => mem_subgroupOf.mpr (subset_closure (Set.mem_range_self (f := f) i)))
    intro σ hσ
    exact mem_subgroupOf.mp (hv (show (⟨σ, hσ⟩ : M) ∈ (⊤ : Subgroup M) from mem_top _))

end Overgroups
