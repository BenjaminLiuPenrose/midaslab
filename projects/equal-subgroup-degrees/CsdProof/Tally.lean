module

public import CsdProof.Param

@[expose] public section

namespace Csd.Family

private theorem split_card {X : Type} [Finite X] (p : X → Prop) :
    Nat.card {x // p x} + Nat.card {x // ¬ p x} = Nat.card X := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

private theorem split_with {X : Type} [Finite X] (q p : X → Prop) :
    Nat.card {x // q x ∧ p x} + Nat.card {x // q x ∧ ¬ p x} = Nat.card {x // q x} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter q p),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter q (fun x => ¬ p x))]
  exact split_card (fun x : {x // q x} => p x.val)

private theorem card_sum_part {X Y : Type} [Finite X] [Finite Y] (p : X ⊕ Y → Prop) :
    Nat.card {x // p x} =
    Nat.card {x // p (.inl x)} + Nat.card {y // p (.inr y)} := by
  rw [Nat.card_congr (Equiv.subtypeSum (p := p)), Nat.card_sum]

private abbrev Live (n : ℕ) := {B : Subgroup (V n) // active B}

private theorem cyclic_card (p n : ℕ) [Fact p.Prime]
    (h : Nat.card {B : Subgroup (V n) // IsCyclic B} = 8*(n+2)+4)
    (ha : Nat.card {B : Subgroup (V n) // active B ∧ IsCyclic B} = 8) :
    Nat.card {x : Param p n // ok x} = 8*(p+2*n+3) := by
  have part := split_with (fun B : Subgroup (V n) => IsCyclic B) active
  have swap (p : Subgroup (V n) → Prop) :
      Nat.card {B : Subgroup (V n) // IsCyclic B ∧ p B} =
        Nat.card {B : Subgroup (V n) // p B ∧ IsCyclic B} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))
  rw [swap active, swap (fun B => ¬ active B), ha, h] at part
  have hi : Nat.card {B : Subgroup (V n) // ¬ active B ∧ IsCyclic B} = 8*n+12 := by omega
  have e : {t : ZMod p × Live n // IsCyclic t.2.val} ≃ ZMod p × {B : Live n // IsCyclic B.val} :=
    { toFun := fun t => (t.val.1, ⟨t.val.2, t.property⟩)
      invFun := fun t => ⟨(t.1, t.2.val), t.2.property⟩ }
  rw [card_sum_part (@ok p n), card_sum_part (fun x => @ok p n (.inr x))]
  change Nat.card {B : Subgroup (V n) // ¬ active B ∧ IsCyclic B} +
    (Nat.card {B : {B : Subgroup (V n) // ¬ active B} // IsCyclic B.val} +
      Nat.card {t : ZMod p × Live n // IsCyclic t.2.val}) = 8*(p+2*n+3)
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun B => ¬ active B)
      (fun B : Subgroup (V n) => IsCyclic B)),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter active
      (fun B : Subgroup (V n) => IsCyclic B)), hi, ha]
  ring

private abbrev Distinct (p : ℕ) := {s : ZMod p × ZMod p // s.1 ≠ s.2}

private theorem distinct_card (p : ℕ) [Fact p.Prime] : Nat.card (Distinct p) = p * (p-1) := by
  have e : {t : ZMod p × ZMod p // t.1 = t.2} ≃ ZMod p :=
    { toFun := fun t => t.val.1
      invFun := fun i => ⟨(i,i),rfl⟩
      left_inv := by rintro ⟨⟨i,j⟩, (hj : i = j)⟩; subst j; rfl }
  have part := split_card (fun t : ZMod p × ZMod p => t.1 = t.2)
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod] at part
  rw [Nat.mul_sub, Nat.mul_one]
  apply Nat.eq_sub_of_add_eq
  rw [Nat.add_comm]
  exact part

/-- A bad pair has two distinct labels and two independently chosen active projections. -/
private theorem pair_count (p n : ℕ) [Fact p.Prime]
    (Q : Param p n → Prop) (P : Live n → Prop)
    (h : ∀ i B, Q (.inr (.inr (i, B))) ↔ P B) :
    Nat.card {r : Param p n × Param p n // Q r.1 ∧ Q r.2 ∧ compat r.1 r.2} +
      p * (p-1) * (Nat.card {B // P B} * Nat.card {B // P B}) = Nat.card {x // Q x} * Nat.card {x // Q x} := by
  let f : Distinct p × ({B // P B} × {B // P B}) →
      {r : Param p n × Param p n // Q r.1 ∧ Q r.2 ∧ ¬ compat r.1 r.2} := fun ⟨⟨⟨i,j⟩,hne⟩,B,C⟩ =>
    ⟨(.inr (.inr (i, B.val)), .inr (.inr (j, C.val))),
      (h i B.val).mpr B.property, (h j C.val).mpr C.property, hne⟩
  have bf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨⟨i,j⟩,hij⟩,⟨B,hB⟩,⟨C,hC⟩⟩ ⟨⟨⟨k,l⟩,hkl⟩,⟨D,hD⟩,⟨E,hE⟩⟩ h'
      simpa [f, and_assoc, and_left_comm, and_comm] using h'
    · rintro ⟨⟨a | b | ⟨i,B⟩, c | d | ⟨j,C⟩⟩, hx, hy, hn⟩
      all_goals try exact (hn trivial).elim
      exact ⟨⟨⟨(i,j),hn⟩,⟨B,(h i B).mp hx⟩,⟨C,(h j C).mp hy⟩⟩,rfl⟩
  have bad := Nat.card_congr (Equiv.ofBijective f bf)
  rw [Nat.card_prod, Nat.card_prod, distinct_card] at bad
  have s := split_with (fun r : Param p n × Param p n => Q r.1 ∧ Q r.2) (fun r => compat r.1 r.2)
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := Q) (q := Q)), Nat.card_prod] at s
  simp only [and_assoc] at s
  rw [bad]
  exact s

/-- Exact subgroup and ordered permuting-pair counts, before and after restricting to cyclic subgroups. -/
theorem tally (p n : ℕ) [Fact p.Prime] (h : Nat.card (Subgroup (V n)) = 27*(n+2) ∧
    Nat.card {B : Subgroup (V n) // active B} = 27 ∧
    Nat.card {B : Subgroup (V n) // IsCyclic B} = 8*(n+2)+4 ∧
    Nat.card {B : Subgroup (V n) // active B ∧ IsCyclic B} = 8) :
    Nat.card (Param p n) = 27*(p+2*n+3) ∧
    Nat.card {x : Param p n // ok x} = 8*(p+2*n+3) ∧
    Nat.card {r : Param p n × Param p n // compat r.1 r.2} +
      p*(p-1)*27^2 = (27*(p+2*n+3))^2 ∧
    Nat.card {r : Param p n × Param p n // ok r.1 ∧ ok r.2 ∧ compat r.1 r.2} +
      p*(p-1)*8^2 = (8*(p+2*n+3))^2 := by
  obtain ⟨hall, hlive, hcyc, hboth⟩ := h
  have t := split_card (@active n)
  rw [hall, hlive] at t
  have hi : Nat.card {B : Subgroup (V n) // ¬ active B} = 27*(n+1) := by omega
  have total : Nat.card (Param p n) = 27*(p+2*n+3) := by
    unfold Param
    rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_zmod, hall, hi, hlive]
    ring
  have cyc := cyclic_card p n hcyc hboth
  refine ⟨total,cyc,?_,?_⟩
  · have s := pair_count p n (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
    simp only [true_and, Nat.card_subtype_true, total, Live, hlive] at s
    simpa only [sq] using s
  · have s := pair_count p n ok (fun B => IsCyclic B.val) (fun _ _ => Iff.rfl)
    rw [cyc, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (@active n)
      (fun B : Subgroup (V n) => IsCyclic B)), hboth] at s
    simpa only [sq] using s

end Csd.Family
