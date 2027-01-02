module
public import CyclicityProof.Counts
open SemidirectProduct Subgroup
namespace CycReal

variable {A B : Type*} [CommGroup A] [Group B] [Finite A] [Finite B]
  [IsCyclic A] [IsCyclic B] (f : B →* MulAut A) (g : B)

@[expose] public def High (H : Subgroup (A ⋊[f] B)) : Prop :=
  ∃ x : A, (⟨x,g⟩ : A ⋊[f] B) ∈ H

private def box (U : Subgroup A) : Subgroup (A ⋊[f] B) where
  carrier := {z | z.left ∈ U}
  one_mem' := U.one_mem
  mul_mem' := by
    intro x y hx hy
    have stable : U.map (f x.right).toMonoidHom = U := by
      apply IsCyclic.subgroup_eq_iff_card_eq.mpr
      exact (Nat.card_congr (U.equivMapOfInjective _ (f x.right).injective).toEquiv).symm
    exact U.mul_mem hx (stable ▸ (show f x.right y.left ∈ U.map (f x.right).toMonoidHom from
      ⟨_,hy,rfl⟩))
  inv_mem' := by
    intro x hx
    have stable : U.map (f x.right⁻¹).toMonoidHom = U := by
      apply IsCyclic.subgroup_eq_iff_card_eq.mpr
      exact (Nat.card_congr (U.equivMapOfInjective _ (f x.right⁻¹).injective).toEquiv).symm
    exact stable ▸ (show f x.right⁻¹ x.left⁻¹ ∈ U.map (f x.right⁻¹).toMonoidHom from
      ⟨_,U.inv_mem hx,rfl⟩)

omit [Finite A] [Finite B] [IsCyclic A] [IsCyclic B] in
private theorem lift_diff (x y : A) :
    (⟨x,g⟩ : A ⋊[f] B) * (⟨y,g⟩ : A ⋊[f] B)⁻¹ = inl (x/y) := by
  ext <;> simp [div_eq_mul_inv]

variable {f g}

omit [Finite A] [Finite B] [IsCyclic A] [IsCyclic B] in
private theorem same_lift (gen : zpowers g = ⊤) {H K : Subgroup (A ⋊[f] B)}
    (e : H.comap inl = K.comap inl) {x : A}
    (hx : (⟨x,g⟩ : A ⋊[f] B) ∈ H) (kx : (⟨x,g⟩ : A ⋊[f] B) ∈ K) : H = K := by
  ext z
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (show z.right ∈ zpowers g by rw [gen]; trivial)
  let t : A ⋊[f] B := (⟨x,g⟩ : A ⋊[f] B) ^ (i : ℤ)
  have ti : t.right = z.right := by
    change rightHom t = z.right
    unfold t
    rw [map_zpow]
    exact hi
  have ha : z * t⁻¹ = inl (z.left/t.left) := by
    have u := lift_diff f z.right z.left t.left
    rw [← ti] at u
    have eq : (⟨z.left,t.right⟩ : A ⋊[f] B) = z := by ext <;> simp [ti]
    rwa [eq] at u
  have h : inl (z.left/t.left) ∈ H ↔ inl (z.left/t.left) ∈ K :=
    SetLike.ext_iff.mp e _
  rw [← ha, H.mul_mem_cancel_right (H.inv_mem (H.zpow_mem hx i)),
    K.mul_mem_cancel_right (K.inv_mem (K.zpow_mem kx i))] at h
  exact h

omit [Finite B] [IsCyclic B] in
private theorem realize (free : ∀ a : A, f g a = a → a = 1)
    (U : Subgroup A) (x : A) :
    ∃ H : Subgroup (A ⋊[f] B), H.comap inl = U ∧ (⟨x,g⟩ : A ⋊[f] B) ∈ H := by
  have inj : Function.Injective (fun z : A => z / f g z) := by
    intro a b e
    dsimp only at e
    apply div_eq_one.mp
    apply free
    rw [map_div]
    calc
      _ = (b / f g b) * f g a / b := by simp [div_eq_mul_inv,mul_comm,mul_left_comm]
      _ = a / b := by rw [← e,div_mul_cancel]
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj x
  change z / f g z = x at hz
  refine ⟨(box f U).comap (MulAut.conj (inl z : A ⋊[f] B)⁻¹).toMonoidHom, ?_,?_⟩
  · ext a
    change (MulAut.conj (inl z : A ⋊[f] B)⁻¹ (inl a)).left ∈ U ↔ a ∈ U
    simp [ mul_comm]
  · change (MulAut.conj (inl z : A ⋊[f] B)⁻¹ ⟨x,g⟩).left ∈ U
    simp [← hz,div_eq_mul_inv,mul_assoc]

omit [Finite A] [Finite B] [IsCyclic A] in
private theorem high_cyclic {H : Subgroup (A ⋊[f] B)} (h : High f g H)
    (free : ∀ a : A, f g a = a → a = 1) :
    IsCyclic H ↔ H.comap inl = ⊥ := by
  constructor
  · intro hc
    obtain ⟨x,hx⟩ := h
    apply eq_bot_iff.mpr
    intro a ha
    have e := congrArg (fun u : H => u.val.left)
      (hc.isMulCommutative.is_comm.comm ⟨⟨x,g⟩,hx⟩ ⟨inl a,ha⟩)
    change x * f g a = a * f 1 x at e
    rw [map_one, MulAut.one_apply,mul_comm a x] at e
    exact mem_bot.mpr (free a (mul_left_cancel e))
  · intro e
    apply isCyclic_of_injective (rightHom.comp H.subtype)
    rw [← MonoidHom.ker_eq_bot_iff]
    apply eq_bot_iff.mpr
    rintro ⟨z,hz⟩ h
    have r : z.right = 1 := h
    have t : inl z.left = z := by ext <;> simp [r]
    have a : z.left ∈ H.comap inl := by rw [mem_comap,t]; exact hz
    rw [e,mem_bot] at a
    exact mem_bot.mpr (Subtype.ext (by change z = 1; rw [← t,a,map_one]))

public theorem high_counts (gen : zpowers g = ⊤) (free : ∀ a : A, f g a = a → a = 1) :
    Nat.card {H : Subgroup (A ⋊[f] B) // High f g H} = ArithmeticFunction.sigma 1 (Nat.card A) ∧
    Nat.card {H : Subgroup (A ⋊[f] B) // High f g H ∧ IsCyclic H} = Nat.card A := by
  classical
  choose L ker mem using realize free
  have classEq (U : Subgroup A) (x y : A) :
      L U x = L U y ↔ (x : A ⧸ U) = y := by
    rw [QuotientGroup.eq_iff_div_mem]
    constructor
    · intro e
      have h := mem U x
      rw [e] at h
      have hx := (L U y).mul_mem h ((L U y).inv_mem (mem U y))
      rw [lift_diff] at hx
      rwa [← ker U y,mem_comap]
    · intro h
      have a : inl (x/y) ∈ L U y := by
        change x/y ∈ (L U y).comap inl
        rwa [ker]
      rw [← lift_diff f g] at a
      exact same_lift gen ((ker U x).trans (ker U y).symm) (mem U x)
        (((L U y).mul_mem_cancel_right ((L U y).inv_mem (mem U y))).mp a)
  constructor
  · let F : (Σ U : Subgroup A, A ⧸ U) → {H : Subgroup (A ⋊[f] B) // High f g H} :=
      fun z => ⟨L z.1 z.2.out,_,mem _ _⟩
    rw [← num_cosets A]
    symm
    apply Nat.card_congr
    apply Equiv.ofBijective F
    constructor
    · rintro ⟨U,x⟩ ⟨V,y⟩ h
      have eq : L U x.out = L V y.out := congrArg Subtype.val h
      have t := congrArg (fun H => Subgroup.comap inl H) eq
      rw [ker,ker] at t
      subst V
      have e := (classEq U _ _).mp eq
      have xy : x = y := (Quotient.out_eq x).symm.trans (e.trans (Quotient.out_eq y))
      rw [xy]
    · rintro ⟨H,x,hx⟩
      let U := H.comap inl
      refine ⟨⟨U,x⟩,Subtype.ext ?_⟩
      change L U (x : A ⧸ U).out = H
      rw [(classEq U _ x).mpr (Quotient.out_eq _)]
      exact same_lift gen (ker U x) (mem U x) hx
  · symm
    let F : A → {H : Subgroup (A ⋊[f] B) // High f g H ∧ IsCyclic H} := fun x =>
      ⟨L ⊥ x, ⟨x,mem _ _⟩, (high_cyclic ⟨x,mem _ _⟩ free).mpr (ker _ _)⟩
    apply Nat.card_congr
    apply Equiv.ofBijective F
    constructor
    · intro x y h
      have eq : L ⊥ x = L ⊥ y := congrArg Subtype.val h
      exact div_eq_one.mp (mem_bot.mp (QuotientGroup.eq_iff_div_mem.mp ((classEq ⊥ _ _).mp eq)))
    · rintro ⟨H,hH,hc⟩
      have e := (high_cyclic hH free).mp hc
      obtain ⟨x,hx⟩ := hH
      exact ⟨x,Subtype.ext (same_lift gen ((ker ⊥ x).trans e.symm) (mem _ _) hx)⟩

end CycReal
