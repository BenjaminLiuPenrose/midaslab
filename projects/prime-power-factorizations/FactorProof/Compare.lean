module

public import FactorProof.Core
public import FactorProof.Bounds
public import FactorProof.Linear
public import FactorProof.Lifts

@[expose] public section

noncomputable section
namespace Factor
open Function
variable {p : ℕ} [Fact p.Prime] {G Q E : Type} [Group G] [Group Q] [CommGroup E]
    [Finite G] [Finite Q] [Finite E]

theorem proj_card (p : ℕ) (E : Type) [Group E] :
    Nat.card (proj p E).ker = p := by
  let e : (proj p E).ker ≃ Cp p :=
    { toFun := fun z => z.val.2
      invFun := fun x => ⟨(1,x), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext (show 1 = z.val.1 from z.property.symm) rfl)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr (e.trans Multiplicative.toAdd)).trans (Nat.card_zmod p)

theorem proj_onto (p : ℕ) (E : Type) [Group E] : Surjective (proj p E) :=
  fun a => ⟨(a,1),rfl⟩

/-- Compare sections above a chosen common injection on their restrictions. -/
theorem section_compare (q : G →* Q) (hk : Nat.card q.ker = p) (hq : IsPGroup p Q)
    (he : ∀ x : E, x ^ p = 1) {A T : Subgroup Q} {U W : Subgroup E}
    (h : T ≤ A) (k : W ≤ U) (ha : Nat.card A = Nat.card U)
    (ht : Nat.card T = Nat.card W) (i : Sec q T ↪ Sec (proj p E) W) :
    ∃ j : Sec q A ↪ Sec (proj p E) U, ∀ s, res k (j s) = i (res h s) := by
  have aux (a : Sec q T) : ∃ j : {s : Sec q A // res h s = a} ↪
      {t : Sec (proj p E) U // res k t = i a}, ∀ _ : {s : Sec q A // res h s = a}, True := by
    obtain ⟨j⟩ := emb_of_size (X := {s : Sec q A // res h s = a})
        (Y := {t : Sec (proj p E) U // res k t = i a}) (by
          rw [res_eq he k (i a), ← ha, ← ht]
          exact res_le hq q hk h a)
    exact ⟨j, fun _ => trivial⟩
  obtain ⟨j,hj⟩ := fiber_lift (res h) (res k) i (fun _ _ => True) aux
  exact ⟨j, fun s => (hj s).1⟩

theorem choice_compare (q : G →* Q) (hk : Nat.card q.ker = p) (hq : IsPGroup p Q)
    (he : ∀ x : E, x ^ p = 1) (hn : Nat.card Q = Nat.card E)
    (r : Pairs Q) (t : Pairs E) (h : SameSizes r t) :
    ∃ j : Choices q r.val.1 r.val.2 ↪ Choices (proj p E) t.val.1 t.val.2,
     ∀ x, liftSize x.val.1 = liftSize (j x).val.1 ∧ liftSize x.val.2 = liftSize (j x).val.2 := by
  let A := r.val.1
  let B := r.val.2
  let U := t.val.1
  let V := t.val.2
  have ht : Nat.card ↥(A ⊓ B) = Nat.card ↥(U ⊓ V) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Q))
    exact (covers_card r.property).symm.trans
      ((congrArg₂ (· * ·) h.1 h.2).trans ((covers_card t.property).trans
        (congrArg (· * Nat.card ↥(U ⊓ V)) hn.symm)))
  obtain ⟨i⟩ := emb_of_size (X := Sec q (A ⊓ B)) (Y := Sec (proj p E) (U ⊓ V)) (by
    rw [sec_eq he, ← ht]
    exact sec_le hq q hk _)
  obtain ⟨a,ha⟩ := section_compare q hk hq he (inf_le_left : A ⊓ B ≤ A)
    (inf_le_left : U ⊓ V ≤ U) h.1 ht i
  obtain ⟨b,hb⟩ := section_compare q hk hq he (inf_le_right : A ⊓ B ≤ B)
    (inf_le_right : U ⊓ V ≤ V) h.2 ht i
  let f := a.optionMap.prodMap b.optionMap
  have hf (z : Option (Sec q A) × Option (Sec q B)) (hz : Good z.1 z.2) :
      Good (f z).1 (f z).2 := by
    rcases z with ⟨_ | s, _ | t⟩
    · trivial
    · trivial
    · trivial
    · change res (inf_le_left : U ⊓ V ≤ U) (a s) ≠ res inf_le_right (b t)
      rw [ha, hb]
      exact i.injective.ne hz
  refine ⟨f.subtypeMap (fun {_} hz => hf _ hz), ?_⟩
  rintro ⟨⟨x,y⟩,_⟩
  change liftSize x = liftSize (Option.map a x) ∧ liftSize y = liftSize (Option.map b y)
  constructor
  · cases x with
    | none => exact congrArg₂ (· * ·) h.1 (hk.trans (proj_card p E).symm)
    | some _ => exact h.1
  · cases y with
    | none => exact congrArg₂ (· * ·) h.2 (hk.trans (proj_card p E).symm)
    | some _ => exact h.2

theorem compare_step (q : G →* Q) (hs : Surjective q)
    (hk : Nat.card q.ker = p) (hz : q.ker ≤ Subgroup.center G)
    (hq : IsPGroup p Q) (he : ∀ x : E, x ^ p = 1) (hn : Nat.card Q = Nat.card E)
    (i : Pairs Q ↪ Pairs E) (hi : ∀ r, SameSizes r (i r)) :
    ∃ j : Pairs G ↪ Pairs (E × Cp p), ∀ x,
      down (proj p E) (proj_onto p E) (j x) = i (down q hs x) ∧ SameSizes x (j x) := by
  apply fiber_lift (down q hs) (down (proj p E) (proj_onto p E)) i SameSizes
  intro r
  have hp : p.Prime := Fact.out
  obtain ⟨e,h₁⟩ := fiber_equiv hs (hk.symm ▸ hp : (Nat.card q.ker).Prime) hz _ _ r.property
  have hp' : (Nat.card (proj p E).ker).Prime := by rw [proj_card]; exact hp
  obtain ⟨d,h₂⟩ := fiber_equiv (proj_onto p E) hp' (by rw [Subgroup.center_eq_top]; exact le_top)
    _ _ (i r).property
  obtain ⟨f,hf⟩ := choice_compare q hk hq he hn r (i r) (hi r)
  let e₁ := (fiberDown q hs r).trans e.symm
  let e₂ := d.trans (fiberDown (proj p E) (proj_onto p E) (i r)).symm
  refine ⟨e₁.toEmbedding.trans (f.trans e₂.toEmbedding), ?_⟩
  intro x
  have a := h₁ (e₁ x)
  have b := h₂ (f (e₁ x))
  have c := hf (e₁ x)
  have hx : e (e₁ x) = fiberDown q hs r x := e.apply_symm_apply _
  rw [hx] at a
  exact ⟨a.1.trans (c.1.trans b.1.symm), a.2.trans (c.2.trans b.2.symm)⟩

theorem step {G Q E : Type} [Group G] [Group Q] [CommGroup E] [Finite G] [Finite Q] [Finite E]
    (q : G →* Q) (hs : Surjective q)
    (hk : Nat.card q.ker = p) (hz : q.ker ≤ Subgroup.center G)
    (hq : IsPGroup p Q) (he : ∀ x : E, x ^ p = 1) (hn : Nat.card Q = Nat.card E)
    (d : Dom Q E) : Dom G (E × Cp p) := by
  obtain ⟨i,hi⟩ := d
  obtain ⟨j,hj⟩ := compare_step q hs hk hz hq he hn i hi
  exact ⟨j, fun x => (hj x).2⟩
end Factor
