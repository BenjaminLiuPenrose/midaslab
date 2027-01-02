module
public import MetacyclicProof.Powers

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

abbrev Cyc (A : Type*) [Group A] := {H : Subgroup A // IsCyclic H}

def generated (G : Type*) [Group G] (x : G) : Cyc G :=
  ⟨zpowers x,(zpowers x).isCyclic_iff_exists_zpowers_eq.mpr ⟨x,rfl⟩⟩

-- Adapted from the elementary generator count in Run24h/14-abelian/Enumeration.
theorem generator_count (H : Cyc G) :
    Nat.card {x : G // generated G x = H} = Nat.totient (Nat.card H.val) := by
  have hcy : IsCyclic H.val := H.property
  let := Fintype.ofFinite H.val
  have e (x : G) : generated G x = H ↔ x ∈ H.val ∧ orderOf x = Nat.card H.val := by
    change (⟨_, _⟩ : Cyc G) = H ↔ _
    constructor
    · intro h
      have hh : zpowers x = H.val := congrArg Subtype.val h
      rw [← hh, Nat.card_zpowers]
      exact ⟨mem_zpowers x, rfl⟩
    · rintro ⟨hm,ho⟩
      exact Subtype.ext (eq_of_le_of_card_ge (zpowers_le.mpr hm)
        (by rw [Nat.card_zpowers, ho]))
  rw [Nat.card_congr (Equiv.subtypeEquivRight e),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x : G => x ∈ H.val) (fun x => orderOf x = Nat.card H.val))]
  change Nat.card {x : H.val // orderOf (H.val.subtype x) = Nat.card H.val} = _
  simp only [orderOf_injective H.val.subtype H.val.subtype_injective]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (by rw [Nat.card_eq_fintype_card])


def weight (x : G) : ℚ := (Nat.totient (orderOf x) : ℚ)⁻¹

def csd (A : Type*) [Group A] : ℚ :=
  (Nat.card {z : Cyc A × Cyc A // Perm z.1.val z.2.val} : ℚ) / (Nat.card (Cyc A) : ℚ)^2

variable [Fintype G] [Fintype (Cyc G)]

theorem weighted (u : Cyc G → ℚ) :
    (∑ x : G, weight x * u (generated G x)) = ∑ H, u H := by
  rw [← Fintype.sum_fiberwise (generated G)]
  refine Finset.sum_congr rfl fun H _ => ?_
  let T := {x : G // generated G x = H}
  have h (x : T) : orderOf x.val = Nat.card H.val := by
    have he : zpowers x.val = H.val := congrArg Subtype.val x.property
    rw [← he,Nat.card_zpowers]
  have hp := Nat.totient_pos.mpr (Nat.card_pos (α:=H.val))
  have hc : Fintype.card T = Nat.totient (Nat.card H.val) := by
    rw [← Nat.card_eq_fintype_card]
    exact generator_count H
  calc
    _ = ∑ _x : T, (Nat.totient (Nat.card H.val) : ℚ)⁻¹ * u H := by
      apply Finset.sum_congr rfl
      intro x _
      rw [weight,h x,x.property]
    _ = u H := by
      rw [sum_const,card_univ,hc,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀,one_mul]
      positivity

theorem denominator : (∑ x : G, weight x) = (Nat.card (Cyc G) : ℚ) := by
  let _ := Fintype.ofFinite (Cyc G)
  simpa [Nat.card_eq_fintype_card] using (weighted (G:=G) (fun _ => 1))

theorem numerator :
    (∑ x : G, weight x * ∑ y : G, weight y *
      (if Perm (zpowers x) (zpowers y) then (1:ℚ) else 0)) =
      (Nat.card {z : Cyc G × Cyc G // Perm z.1.val z.2.val} : ℚ) := by
  let _ := Fintype.ofFinite (Cyc G)
  let u := fun A B : Cyc G => if Perm A.val B.val then (1:ℚ) else 0
  calc
    _ = ∑ x : G, weight x * ∑ B, u (generated G x) B := by
      exact Finset.sum_congr rfl fun x _ => congrArg (weight x * ·) (weighted (u (generated G x)))
    _ = ∑ z : Cyc G × Cyc G, u z.1 z.2 := by
      rw [Fintype.sum_prod_type]
      exact weighted fun A => ∑ B, u A B
    _ = _ := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
      simp [u]

end
end MetaCsd
