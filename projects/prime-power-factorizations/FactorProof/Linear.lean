module

public import FactorProof.Base

@[expose] public section

noncomputable section
namespace Factor

private def sectionCharacters {p : ℕ} {E : Type} [Group E] (A : Subgroup E) :
    Sec (proj p E) A ≃ (A →* Cp p) where
  toFun s := (MonoidHom.snd E (Cp p)).comp s.val
  invFun χ := ⟨A.subtype.prod χ, fun _ => rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro a
    exact Prod.ext (s.property a).symm rfl
  right_inv _ := by rfl

private theorem countLinear {p : ℕ} [Fact p.Prime] (V : Type) [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] : Nat.card (V →+ ZMod p) = Nat.card V := by
  let : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let l : (V →+ ZMod p) ≃ (V →ₗ[ZMod p] ZMod p) :=
    (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
  let d := (Module.finBasis (ZMod p) V).toDualEquiv
  exact Nat.card_congr (l.trans d.symm.toEquiv)

private theorem splitLinear (p : ℕ) [Fact p.Prime] {V W : Type}
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]
    (i : V →+ W) (hi : Function.Injective i) :
    ∃ g : W →+ V, ∀ x : V, g (i x) = x := by
  let f := i.toZModLinearMap p
  obtain ⟨g, gh⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨g.toAddMonoidHom, fun x => LinearMap.congr_fun gh x⟩

section
variable {p : ℕ} [Fact p.Prime] {E : Type} [CommGroup E] [Finite E]

omit [Fact p.Prime] [Finite E] in
private theorem subExp (he : ∀ x : E, x ^ p = 1) (A : Subgroup E) :
    ∀ x : Additive A, p • x = 0 := by
  intro x
  apply Additive.toMul.injective
  change (x.toMul : A) ^ p = 1
  exact Subtype.ext (he _)

private theorem charCount (he : ∀ x : E, x ^ p = 1) (A : Subgroup E) :
    Nat.card (A →* Cp p) = Nat.card A := by
  let : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (subExp he A)
  let e : (A →* Cp p) ≃ (Additive A →+ ZMod p) := MonoidHom.toAdditiveLeft
  rw [Nat.card_congr e, countLinear (p := p) (Additive A)]
  exact Nat.card_congr Additive.toMul

theorem sec_eq (he : ∀ x : E, x ^ p = 1) (A : Subgroup E) :
    Nat.card (Sec (proj p E) A) = Nat.card A :=
  (Nat.card_congr (sectionCharacters (p := p) A)).trans (charCount he A)

omit [Finite E] in
private theorem split_inclusion (he : ∀ x : E, x ^ p = 1)
    {A T : Subgroup E} (h : T ≤ A) :
    ∃ g : A →* T, ∀ x : T, g (Subgroup.inclusion h x) = x := by
  let : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (subExp he A)
  let : Module (ZMod p) (Additive T) := AddCommGroup.zmodModule (subExp he T)
  let i : Additive T →+ Additive A := MonoidHom.toAdditive (Subgroup.inclusion h)
  have hi : Function.Injective i := by
    intro x y e
    exact Additive.toMul.injective (Subgroup.inclusion_injective h (congrArg Additive.toMul e))
  obtain ⟨g, hg⟩ := splitLinear p i hi
  refine ⟨MonoidHom.toAdditive.symm g, fun x => ?_⟩
  exact congrArg Additive.toMul (hg (Additive.ofMul x))

end

private theorem uniformHomFiber {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]
    (f : X →* Y) (hf : Function.Surjective f) (y : Y) :
    Nat.card {x : X // f x = y} = Nat.card X / Nat.card Y := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have same (z : Y) : Nat.card {x : X // f x = z} = Nat.card {x : X // f x = y} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    exact MonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y)
  have total := Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [Nat.card_sigma] at total
  simp_rw [same] at total
  rw [total, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.mul_div_cancel_left _ Nat.card_pos]

theorem res_eq {p : ℕ} [Fact p.Prime] {E : Type} [CommGroup E] [Finite E]
    (he : ∀ x : E, x ^ p = 1) {A T : Subgroup E} (h : T ≤ A)
    (s : Sec (proj p E) T) :
    Nat.card {t : Sec (proj p E) A // res h t = s} = Nat.card A / Nat.card T := by
  let f : (A →* Cp p) →* (T →* Cp p) :=
    { toFun := fun χ => χ.comp (Subgroup.inclusion h)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨g, hg⟩ := split_inclusion he h
  have hf : Function.Surjective f := by
    intro χ
    refine ⟨χ.comp g, MonoidHom.ext fun x => ?_⟩
    exact congrArg χ (hg x)
  let e : {t : Sec (proj p E) A // res h t = s} ≃
      {χ : A →* Cp p // f χ = sectionCharacters T s} :=
    Equiv.subtypeEquiv (sectionCharacters A) fun t =>
      (sectionCharacters (p := p) T).injective.eq_iff.symm
  have : Finite (A →* Cp p) := Finite.of_injective
    (sectionCharacters (p := p) A).symm (sectionCharacters (p := p) A).symm.injective
  have : Finite (T →* Cp p) := Finite.of_injective
    (sectionCharacters (p := p) T).symm (sectionCharacters (p := p) T).symm.injective
  rw [Nat.card_congr e, uniformHomFiber f hf, charCount he A, charCount he T]

end Factor
