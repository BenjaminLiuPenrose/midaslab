module

public import Overgroups.Obstructions

@[expose] public section

/-!
# A strict increase in orbit size

A proper supplement containing P cannot be transitive on the cosets
of H. Adjoining the normal subgroup N therefore strictly increases the
orbit of the basepoint under P.
-/

namespace Overgroups
open Subgroup

/-- The new factor in the orbit length is a nontrivial divisor of the
order of N. Neither H nor the supplement U needs to be normal. -/
theorem crown_step {G : Type} [Group G] [Finite G] (H P N : Subgroup G)
    [P.Normal] [N.Normal] (hr : RigidOver ⊥ H)
    (h : ∃ U : Subgroup G, P ≤ U ∧ U < ⊤ ∧ U ⊔ N = ⊤) :
    ∃ d : ℕ, 1 < d ∧ d ∣ Nat.card N ∧
      (H ⊔ P).index = d * (H ⊔ (P ⊔ N)).index := by
  obtain ⟨U,hp,hu,he⟩ := h
  let L := H ⊔ P
  have hne : ¬ N ≤ L := by
    intro hn
    apply hu.ne
    apply rigid_enlarge H P hr U hp
    intro g
    have hmem : g ∈ (↑(U ⊔ N) : Set G) := by rw [he]; exact mem_top _
    rw [mul_normal] at hmem
    obtain ⟨u,hu',n,hn',rfl⟩ := hmem
    exact ⟨n,hn hn',by simpa using hu'⟩
  have hprod : L.relIndex (L ⊔ N) * Nat.card (L ⊓ N : Subgroup G) = Nat.card N := by
    have h₁ := L.relIndex_mul_card (L ⊔ N)
    have h₂ := N.relIndex_mul_card (L ⊔ N)
    rw [inf_of_le_left le_sup_left] at h₁
    rw [inf_of_le_left le_sup_right, relIndex_sup_right] at h₂
    have h₃ := N.relIndex_mul_card L
    rw [inf_comm] at h₃
    apply Nat.eq_of_mul_eq_mul_left (show 0 < N.relIndex L from (N.subgroupOf L).index_pos)
    rw [mul_left_comm, h₃, h₁, h₂]
  refine ⟨L.relIndex (L ⊔ N), ?_, dvd_of_mul_right_eq _ hprod, ?_⟩
  · have hpos : 0 < L.relIndex (L ⊔ N) := (L.subgroupOf (L ⊔ N)).index_pos
    have hnot : L.relIndex (L ⊔ N) ≠ 1 :=
      fun h1 => hne (le_sup_right.trans (relIndex_eq_one.mp h1))
    omega
  · rw [← sup_assoc]
    exact (relIndex_mul_index (show L ≤ L ⊔ N from le_sup_left)).symm

end Overgroups
