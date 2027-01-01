module

public import FactorProof.Base

@[expose] public section

noncomputable section
namespace Factor
open Function
variable {G Q E : Type} [Group G] [Group Q] [Group E]

theorem covers_card {A B : Subgroup G} (h : Covers A B) :
    Nat.card A * Nat.card B = Nat.card G * Nat.card ↥(A ⊓ B) := by
  choose a ha b hb hab using h
  let f : G × ↥(A ⊓ B) → A × B := fun z =>
    (⟨a z.1 * z.2.val, A.mul_mem (ha _) z.2.property.1⟩,
      ⟨z.2.val⁻¹ * b z.1, B.mul_mem (B.inv_mem z.2.property.2) (hb _)⟩)
  have hprod (z : G × ↥(A ⊓ B)) : (f z).1.val * (f z).2.val = z.1 := by
    simp [f, mul_assoc, hab]
  have hf : Bijective f := by
    constructor
    · intro x y hxy
      have h₁ : x.1 = y.1 := by rw [← hprod x, hxy, hprod]
      have h₂ := congrArg (fun u : A × B => u.1.val) hxy
      change a x.1 * x.2.val = a y.1 * y.2.val at h₂
      rw [h₁] at h₂
      exact Prod.ext h₁ (Subtype.ext (mul_left_cancel h₂))
    · rintro ⟨x,y⟩
      let z := x.val * y.val
      have he : (a z)⁻¹ * x.val = b z * y.val⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← show a z * b z = x.val * y.val from hab z]
        simp
      have ht : (a z)⁻¹ * x.val ∈ A ⊓ B :=
        ⟨A.mul_mem (A.inv_mem (ha _)) x.property,
          he.symm ▸ B.mul_mem (hb z) (B.inv_mem y.property)⟩
      refine ⟨(z, ⟨_,ht⟩), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change a z * ((a z)⁻¹ * x.val) = x.val
        simp
      · change ((a z)⁻¹ * x.val)⁻¹ * b z = y.val
        rw [he]
        simp [mul_assoc]
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

theorem emb_of_size {X Y : Type} [Finite X] [Finite Y] (h : Nat.card X ≤ Nat.card Y) :
    Nonempty (X ↪ Y) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  apply Embedding.nonempty_of_card_le
  simpa [Nat.card_eq_fintype_card] using h

/-- Lift an injection on the bases to an injection on the total spaces. -/
theorem fiber_lift {X Y U V : Type} (f : X → U) (g : Y → V) (e : U ↪ V)
    (R : X → Y → Prop)
    (w : ∀ a, ∃ j : {x // f x = a} ↪ {y // g y = e a}, ∀ x, R x.val (j x).val) :
    ∃ j : X ↪ Y, ∀ x, g (j x) = e (f x) ∧ R x (j x) := by
  choose j hj using w
  let J (x : X) := (j (f x) ⟨x,rfl⟩).val
  have hJ (x) : g (J x) = e (f x) := (j (f x) ⟨x,rfl⟩).property
  have aux (a) (x : {x // f x = a}) : J x.val = (j a x).val := by
    rcases x with ⟨x,rfl⟩
    rfl
  have hi : Injective J := by
    intro x y h
    have hh := e.injective ((hJ x).symm.trans ((congrArg g h).trans (hJ y)))
    have hk : j (f y) ⟨x,hh⟩ = j (f y) ⟨y,rfl⟩ := by
      apply Subtype.ext
      rw [← aux, ← aux]
      exact h
    exact congrArg Subtype.val ((j _).injective hk)
  exact ⟨⟨J,hi⟩, fun x => ⟨hJ x, hj (f x) ⟨x,rfl⟩⟩⟩

def SameSizes (r : Pairs G) (s : Pairs E) : Prop :=
  Nat.card r.val.1 = Nat.card s.val.1 ∧ Nat.card r.val.2 = Nat.card s.val.2

def Dom (G E : Type) [Group G] [Group E] : Prop :=
  ∃ i : Pairs G ↪ Pairs E, ∀ r, SameSizes r (i r)

theorem Dom.trans (h : Dom G Q) (k : Dom Q E) : Dom G E := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  exact ⟨i.trans j, fun r => ⟨(hi r).1.trans (hj (i r)).1, (hi r).2.trans (hj (i r)).2⟩⟩

def down (q : G →* Q) (hs : Surjective q) (r : Pairs G) : Pairs Q :=
  ⟨(r.val.1.map q, r.val.2.map q), by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨a,ha,b,hb,rfl⟩ := r.property x
    exact ⟨q a, ⟨a,ha,rfl⟩,q b, ⟨b,hb,rfl⟩, (map_mul q a b).symm⟩⟩

def fiberDown (q : G →* Q) (hs : Surjective q) (r : Pairs Q) :
    {x // down q hs x = r} ≃ Fiber q r.val.1 r.val.2 where
  toFun x := ⟨x.val, by
    have h := congrArg Subtype.val x.property
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  invFun x := ⟨x.val, Subtype.ext (Prod.ext x.property.1 x.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem dom_equiv (e : G ≃* Q) : Dom G Q := by
  let f := down e.toMonoidHom e.surjective
  have inj : Injective f := by
    intro x y h
    have t := congrArg Subtype.val h
    have i := Subgroup.map_injective (f := e.toMonoidHom) e.injective
    exact Subtype.ext (Prod.ext (i (congrArg Prod.fst t)) (i (congrArg Prod.snd t)))
  exact ⟨⟨f,inj⟩, fun r => ⟨Nat.card_congr (e.subgroupMap _).toEquiv,
                              Nat.card_congr (e.subgroupMap _).toEquiv⟩⟩
end Factor
