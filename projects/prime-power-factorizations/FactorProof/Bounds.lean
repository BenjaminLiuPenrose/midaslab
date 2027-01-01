module

public import FactorProof.Base

@[expose] public section

noncomputable section
namespace Factor

variable {p : ℕ} [Fact p.Prime] {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]

private theorem card_step (hq : IsPGroup p Q) {T U : Subgroup Q} (h : T < U) :
    p * Nat.card T ≤ Nat.card U := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hq.to_subgroup T)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hq.to_subgroup U)
  have hp : Nat.Prime p := Fact.out
  have hr := Subgroup.card_lt_of_lt h
  rw [hm, hn, Nat.pow_lt_pow_iff_right hp.one_lt] at hr
  rw [hm, hn, Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right hp.pos hr

omit [Finite G] [Finite Q] in
private theorem agree_adjoin {A T : Subgroup Q} (u v : A →* G) (x : A)
    (ht : ∀ a : A, a.val ∈ T → u a = v a)
    (h : T ≤ A) (hx : u x = v x) (a : A)
    (ha : a.val ∈ T ⊔ Subgroup.closure {x.val}) : u a = v a := by
  have hi : T ⊔ Subgroup.closure {x.val} ≤ (u.eqLocus v).map A.subtype := by
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · intro b hb
      exact ⟨⟨b, h hb⟩, ht ⟨b, h hb⟩ hb, rfl⟩
    · exact Set.singleton_subset_iff.mpr ⟨x, hx, rfl⟩
  obtain ⟨b, hb, he⟩ := hi ha
  have he' : b = a := Subtype.ext he
  subst b
  exact hb

/-- Each additional generator of the base costs at most one choice in the kernel. -/
private theorem family_bound (hq : IsPGroup p Q) (q : G →* Q) (hk : Nat.card q.ker = p)
    (A T : Subgroup Q) (h : T ≤ A) (X : Type) [Finite X] (f : X → Sec q A)
    (hf : Function.Injective f)
    (ha : ∀ i j (a : A), a.val ∈ T → (f i).val a = (f j).val a) :
    Nat.card X * Nat.card T ≤ Nat.card A := by
  classical
  by_cases he : T = A
  · have hu : Nat.card X ≤ 1 := by
      have hsub : Subsingleton X := ⟨fun i j => hf (Subtype.ext (MonoidHom.ext
        (fun a => ha i j a (he.symm ▸ a.property))))⟩
      simpa using Nat.card_le_card_of_injective (fun _ : X => ()) (fun _ _ _ => Subsingleton.elim _ _)
    rw [he]
    simpa using Nat.mul_le_mul_right (Nat.card A) hu
  by_cases hX : Nonempty X
  case neg =>
    have : IsEmpty X := not_nonempty_iff.mp hX
    simp
  obtain ⟨z⟩ := hX
  have hn : ¬ A ≤ T := fun hh => he (le_antisymm h hh)
  have hex : ∃ a : Q, a ∈ A ∧ a ∉ T := by
    by_contra! hh
    exact hn (fun {a} ha' => hh a ha')
  obtain ⟨a, haA, haT⟩ := hex
  let x : A := ⟨a, haA⟩
  let U := T ⊔ Subgroup.closure {x.val}
  have hu : U ≤ A :=
    sup_le h ((Subgroup.closure_le A).mpr (Set.singleton_subset_iff.mpr haA))
  have htu : T < U := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h'
    exact haT (h' ((le_sup_right : Subgroup.closure {x.val} ≤ U) (Subgroup.subset_closure (Set.mem_singleton x.val))))
  let ev : X → q.ker := fun i =>
    ⟨(f i).val x * ((f z).val x)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, (f i).property, (f z).property, mul_inv_cancel]⟩
  let S := fun y : q.ker => { i : X // ev i = y }
  have hr (y : q.ker) : Nat.card (S y) * Nat.card U ≤ Nat.card A := by
    refine family_bound hq q hk A U hu (S y) (fun i => f i.val)
      (hf.comp Subtype.val_injective) ?_
    intro i j b hb
    have ht : ev i.val = ev j.val := i.property.trans j.property.symm
    have hx : (f i.val).val x = (f j.val).val x := mul_right_cancel (congrArg Subtype.val ht)
    exact agree_adjoin _ _ x (ha _ _) h hx b hb
  let := Fintype.ofFinite q.ker
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun y : q.ker => Nat.card (S y) * Nat.card U)
    (Nat.card A) (fun y _ => hr y)
  have hsum' : Nat.card X * Nat.card U ≤ p * Nat.card A := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv ev), Nat.card_sigma, Finset.sum_mul]
    simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card, hk, smul_eq_mul] using hsum
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ (card_step hq htu)) hsum'
termination_by Nat.card A - Nat.card T
decreasing_by
  change Nat.card A - Nat.card U < Nat.card A - Nat.card T
  have := Subgroup.card_lt_of_lt htu
  have := Subgroup.card_le_of_le hu
  omega

theorem res_le (hq : IsPGroup p Q) (q : G →* Q) (hk : Nat.card q.ker = p)
    {A T : Subgroup Q} (h : T ≤ A) (s : Sec q T) :
    Nat.card {t : Sec q A // res h t = s} ≤ Nat.card A / Nat.card T := by
  apply (Nat.le_div_iff_mul_le Nat.card_pos).mpr
  refine family_bound hq q hk A T h _ Subtype.val Subtype.val_injective ?_
  intro i j a ha
  exact congrArg (fun t : Sec q T => t.val ⟨a.val, ha⟩) (i.property.trans j.property.symm)

theorem sec_le (hq : IsPGroup p Q) (q : G →* Q) (hk : Nat.card q.ker = p)
    (A : Subgroup Q) : Nat.card (Sec q A) ≤ Nat.card A := by
  have h := family_bound hq q hk A ⊥ bot_le _ (id : Sec q A → _) Function.injective_id
    (by
      intro i j a ha
      have he : a = 1 := Subtype.ext (Subgroup.mem_bot.mp ha)
      simp [he])
  simpa using h

end Factor
