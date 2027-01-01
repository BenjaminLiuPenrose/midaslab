module

public import GapProof.CrossWeight

@[expose] public section

namespace Gap.Cross

open Subgroup
open scoped Pointwise Classical

variable {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    {P Q H Y : Subgroup G} {w : Subgroup G → ℚ}

/-- A conjugate, keeping precisely the data needed for counting. -/
structure Copy (w : Subgroup G → ℚ) (Q H Y : Subgroup G) : Prop where
  le : Y ≤ H
  card : Nat.card Y = Nat.card Q
  cyclic : IsCyclic Y
  weight : w Y = w Q

omit [Finite G] in
theorem Copy.act (hw : Rules w) (hy : Copy w Q H Y) {x : G} (hx : x ∈ H) :
    Copy w Q H (ConjAct.toConjAct x • Y) := by
  change Copy w Q H (Y.map (MulAut.conj x).toMonoidHom)
  refine ⟨map_le_iff_le_comap.mpr (fun y h => ?_),?_,?_,(hw.conj x Y).trans hy.weight⟩
  · exact H.mul_mem (H.mul_mem hx (hy.le h)) (H.inv_mem hx)
  · exact (card_map_of_injective (MulAut.conj x).injective).trans hy.card
  · exact ((MulAut.conj x).subgroupMap Y).isCyclic.mp hy.cyclic

/-- Three distinct conjugates of the cyclic complement are enough. -/
theorem triple (hw : Rules w) (hc : (Nat.card P).Coprime (Nat.card Q)) (cq : IsCyclic Q)
    (hn : Q ≤ normalizer P) (act : ¬ Q ≤ centralizer (P : Set G)) :
    ∃ Y Z, Copy w Q (P ⊔ Q) Y ∧ Copy w Q (P ⊔ Q) Z ∧
      Q ≠ Y ∧ Q ≠ Z ∧ Y ≠ Z := by
  have notn : ¬ P ≤ normalizer Q := by
    intro h
    apply act
    apply commutator_eq_bot_iff_le_centralizer.mp
    have le := le_inf (le_normalizer_iff_commutator_le_right.mp hn)
      (le_normalizer_iff_commutator_le_left.mp h)
    exact le_bot_iff.mp (le.trans (disjoint_of_coprime_natCard hc).eq_bot.le)
  have badmem {U V : Subgroup G} (h : ¬ U ≤ V) : ∃ x ∈ U, x ∉ V := by
    by_contra! hk
    exact h (fun x hx => hk x hx)
  obtain ⟨x,hx,hx'⟩ := badmem notn
  let Y := ConjAct.toConjAct x • Q
  have hY : Q ≠ Y := fun h => hx' (conjAct_pointwise_smul_iff.mp h.symm)
  have yc : Copy w Q (P ⊔ Q) Y := Copy.act hw ⟨le_sup_right,rfl,cq,rfl⟩
     ((le_sup_left : P ≤ P ⊔ Q) hx)
  have qny : ¬ Q ≤ normalizer Y := by
    intro h
    have perm : Perm Q Y := set_mul_normalizer_comm _ _ h
    have le := absorb (le_sup_right : Q ≤ P ⊔ Q) yc.le
      ((card_join hn hc).trans (congrArg (Nat.card P * ·) yc.card.symm))
      (yc.card.symm ▸ hc) perm yc.card.dvd
    exact hY (eq_of_le_of_card_ge le yc.card.ge).symm
  obtain ⟨y,hy,hy'⟩ := badmem qny
  let Z := ConjAct.toConjAct y • Y
  have hnz : Y ≠ Z := fun h => hy' (conjAct_pointwise_smul_iff.mp h.symm)
  refine ⟨Y,Z,yc,Copy.act hw yc ((le_sup_right : Q ≤ P ⊔ Q) hy),hY,?_,hnz⟩
  intro he
  have e : ConjAct.toConjAct y • Q = Q := conjAct_pointwise_smul_eq_self (le_normalizer hy)
  exact hY (MulAction.injective (ConjAct.toConjAct y) (e.trans he))

omit [Fintype (Subgroup G)] in
/-- A cyclic group containing the full q-part of the order cannot permute
with two distinct cyclic subgroups of that order. -/
theorem bad_large {C : Subgroup G} {n : ℕ} (he : Nat.card H = n * Nat.card Q)
    (hc : n.Coprime (Nat.card Q)) (hq : Q ≤ H) (cq : IsCyclic Q)
    (hy : Y ≤ H) (cy : IsCyclic Y) (eq : Nat.card Y = Nat.card Q) (ne : Q ≠ Y)
    (hC : C ≤ H) (cc : IsCyclic C) (hd : Nat.card Q ∣ Nat.card C) :
    ¬ Good C := by
  intro good
  have a := absorb hC hq he hc (good Q cq) hd
  have b := absorb hC hy (he.trans (congrArg (n * ·) eq.symm)) (eq.symm ▸ hc)
    (good Y cy) (eq.symm ▸ hd)
  exact ne (eq_of_le_of_card_ge (cyclic_le cc a b eq.symm.dvd) eq.le)

end Gap.Cross
