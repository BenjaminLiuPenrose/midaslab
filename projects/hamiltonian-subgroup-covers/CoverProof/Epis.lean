module
public import CoverProof.Quotients

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {Q : Type*} [Group Q] [Finite Q]

def Presents (N : Subgroup G) (Q : Type*) [Group Q] :=
  ∃ f : G →* Q, Function.Surjective f ∧ f.ker = N

abbrev epimorphisms (G Q : Type*) [Group G] [Group Q] :=
  {f : G →* Q // Function.Surjective f}

def mult (G Q : Type*) [Group G] [Group Q] :=
  Nat.card (epimorphisms G Q) / Nat.card (Q ≃* Q)

omit [Finite G] [Finite Q] in
theorem epi_index (f : G →* Q) (hf : Function.Surjective f) :
    f.ker.index = Nat.card Q := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv

omit [Finite G] [Finite Q] in
theorem epi_aut (f g : G →* Q) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) : ∃ e : Q ≃* Q, ∀ x, e (f x) = g x := by
  let a := QuotientGroup.quotientKerEquivOfSurjective f hf
  let b := QuotientGroup.quotientKerEquivOfSurjective g hg
  let i := QuotientGroup.quotientMulEquivOfEq h
  refine ⟨a.symm.trans (i.trans b),fun x => ?_⟩
  have e : a.symm (f x) = QuotientGroup.mk x := a.symm_apply_apply (QuotientGroup.mk x)
  rw [MulEquiv.trans_apply,e]
  rfl

omit [Finite G] [Finite Q] in
theorem epi_fibre {N : Subgroup G} (h : Presents N Q) :
    Nat.card {f : epimorphisms G Q // f.val.ker = N} = Nat.card (Q ≃* Q) := by
  obtain ⟨f,hf,rfl⟩ := h
  let a : (Q ≃* Q) → {g : epimorphisms G Q // g.val.ker = f.ker} := fun e =>
    ⟨⟨e.toMonoidHom.comp f,e.surjective.comp hf⟩,MonoidHom.ker_comp_of_injective _ _ e.injective⟩
  have ha : Function.Bijective a := by
    constructor
    · intro e t h
      apply MulEquiv.ext
      intro q
      obtain ⟨x,rfl⟩ := hf q
      exact congrArg (fun z : {g : epimorphisms G Q // g.val.ker = f.ker} => z.val.val x) h
    · intro g
      obtain ⟨e,he⟩ := epi_aut f g.val.val hf g.val.property g.property.symm
      exact ⟨e,Subtype.ext (Subtype.ext (MonoidHom.ext he))⟩
  exact (Nat.card_congr (Equiv.ofBijective a ha)).symm

theorem multiplicity (G Q : Type*) [Group G] [Group Q] [Finite G] [Finite Q] :
    ((allSubs G).filter fun N => Presents N Q).card = mult G Q := by
  let : Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (⇑f : G → Q))
    (fun _ _ h => DFunLike.coe_injective h)
  let := Fintype.ofFinite (epimorphisms G Q)
  let S := (allSubs G).filter fun N => Presents N Q
  let k (f : epimorphisms G Q) := f.val.ker
  have hk : ∀ f ∈ univ, k f ∈ S :=
    fun f _ => mem_filter.mpr ⟨all_mem _,f.val,f.property,rfl⟩
  have hN (N : Subgroup G) (hN : N ∈ S) :
      (univ.filter fun f => k f = N).card = Nat.card (Q ≃* Q) := by
    rw [← epi_fibre (mem_filter.mp hN).2,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have h : Nat.card (epimorphisms G Q) = S.card * Nat.card (Q ≃* Q) := by
    rw [Nat.card_eq_fintype_card,← card_univ,card_eq_sum_ones,partition univ S k hk (fun _ => 1)]
    simp only [mul_one]
    exact (sum_congr rfl hN).trans (by rw [sum_const,smul_eq_mul])
  rw [mult,h,Nat.mul_div_cancel _ Nat.card_pos]

omit [Finite Q] in
theorem epi_bot (f : G →* Q) (hf : Function.Surjective f) :
    f.ker ≠ ⊥ ↔ Nat.card Q ≠ Nat.card G := by
  rw [← epi_index _ hf]
  have e := f.ker.index_mul_card
  refine not_congr ⟨fun h => by rw [h,Subgroup.index_bot],fun h => ?_⟩
  rw [h] at e
  have h1 : Nat.card f.ker = 1 := Nat.eq_of_mul_eq_mul_left Nat.card_pos (e.trans (mul_one _).symm)
  exact Subgroup.eq_bot_of_card_eq f.ker h1

end
end SubCovers
