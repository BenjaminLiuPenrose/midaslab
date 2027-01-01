module

public import ClassProof.Base

@[expose] public section

namespace Rel

open scoped Pointwise Classical
open Finset

/-- Partition each principal ideal containing A by the join with A.
The cancellation in every such ideal implies cancellation in each fiber. -/
theorem join_fiber_zero {G : Type} [Group G] [Fintype (Subgroup G)]
    (A : Subgroup G) (F : Subgroup G → ℤ)
    (zero : ∀ H : Subgroup G, A ≤ H → ∑ X ∈ below H, F X = 0)
    (H : Subgroup G) :
    (∑ X : Subgroup G, if X ⊔ A = H then F X else 0) = 0 := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases h : A ≤ H
    · have hs : (∑ J ∈ below H, ∑ X : Subgroup G, if X ⊔ A = J then F X else 0) = 0 := by
        rw [sum_comm]
        simp only [sum_ite_eq, mem_below, sup_le_iff, h, and_true]
        simpa only [below, sum_filter] using zero H h
      rwa [sum_eq_single_of_mem H (mem_below.mpr le_rfl)
        (fun J hJ ne => ih J (lt_of_le_of_ne (mem_below.mp hJ) ne))] at hs
    · apply sum_eq_zero
      intro X _
      have ne : X ⊔ A ≠ H := fun e => h (le_sup_right.trans e.le)
      simp [ne]

/-- A nonzero top term of weight one forces a proper normal subgroup
supplementing A. Conjugation by A acts on the fiber over the top subgroup.
If its only fixed point there were the top, the prime p would divide one. -/
theorem forced_quotient {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    {p : ℕ} [Fact p.Prime] (A : Subgroup G) (hp : IsPGroup p A)
    (F : Subgroup G → ℤ) (one : F ⊤ = 1)
    (inv : ∀ g : G, ∀ X : Subgroup G, F (X.map (MulAut.conj g).toMonoidHom) = F X)
    (zero : ∀ H : Subgroup G, A ≤ H → ∑ X ∈ below H, F X = 0) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ N ⊔ A = ⊤ := by
  let : MulAction A (Subgroup G) :=
    MulAction.compHom (Subgroup G) (MulAut.conj.comp A.subtype)
  by_contra fail
  let f (X : Subgroup G) : ℤ :=
    (if X = ⊤ then 1 else 0) - (if X ⊔ A = ⊤ then F X else 0)
  have hinv (g : A) (X : Subgroup G) : f (g • X) = f X := by
    have top_iff (Y : Subgroup G) : g • Y = ⊤ ↔ Y = ⊤ := by
      let c := MulAut.conj (g : G)
      change Y.map c.toMonoidHom = ⊤ ↔ _
      have inj : Function.Injective (Subgroup.map c.toMonoidHom) :=
        Subgroup.map_injective c.injective
      calc
        _ ↔ Y.map c.toMonoidHom = Subgroup.map c.toMonoidHom ⊤ := by
          rw [Subgroup.map_top_of_surjective c.toMonoidHom c.surjective]
        _ ↔ _ := inj.eq_iff
    have join : g • X ⊔ A = g • (X ⊔ A) := by
      have fix : A.map (MulAut.conj (g : G)).toMonoidHom = A :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp (A.le_normalizer g.property)
      change X.map (MulAut.conj (g : G)).toMonoidHom ⊔ A = (X ⊔ A).map (MulAut.conj (g : G)).toMonoidHom
      rw [Subgroup.map_sup, fix]
    have eq : F (g • X) = F X := inv (g : G) X
    simp only [f, join, top_iff, eq]
  have hfix (X : Subgroup G) (hx : ∀ g : A, g • X = X) : f X = 0 := by
    by_cases htop : X = ⊤
    · simp [f, htop, one]
    have hne : X ⊔ A ≠ ⊤ := by
      intro h
      apply fail
      refine ⟨X, Subgroup.normalizer_eq_top_iff.mp ?_, htop, h⟩
      apply top_le_iff.mp
      rw [← h]
      exact sup_le X.le_normalizer (fun g hg =>
        Subgroup.mem_normalizer_iff_map_conj_eq.mpr (hx ⟨g, hg⟩))
    simp [f, htop, hne]
  have hd := weighted_orbit_sum hp f hinv hfix
  apply (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_one
  simpa only [f, sum_sub_distrib, Fintype.sum_ite_eq', join_fiber_zero A F zero, sub_zero] using hd

end Rel
