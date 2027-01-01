module

public import ClassProof.Witness

@[expose] public section

namespace Rel

open Subgroup hiding commutator
open scoped commutatorElement

/-- A nonnilpotent finite group has a prime-power element in the derived
subgroup moved by an element of coprime prime-power order. -/
theorem moved {G : Type} [Group G] [Finite G] (hn : ¬ Group.IsNilpotent G) :
    ∃ (p q : ℕ) (_ : p.Prime) (_ : q.Prime) (x y : G),
      p ≠ q ∧ x ∈ commutator G ∧ IsPGroup p (zpowers x) ∧
      IsPGroup q (zpowers y) ∧ ¬ Commute y x := by
  obtain ⟨p,q,hp,hq,P,Q,hne,pp,pq,_,norm,act,_⟩ := Gap.witness hn
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨y,hy,hy'⟩ := IsConcreteLE.not_le_iff_exists.mp act
  rw [mem_centralizer_iff_commutator_eq_one'] at hy'
  push Not at hy'
  obtain ⟨a,ha,hne'⟩ := hy'
  have hc : ⁅y,a⁆ ∈ P := by
    rw [commutatorElement_def]
    exact P.mul_mem (le_normalizer_iff.mp norm y hy a ha) (P.inv_mem ha)
  refine ⟨p,q,hp,hq,⁅y,a⁆,y,hne,commutator_mem_commutator (mem_top _) (mem_top _),
    pp.to_le (zpowers_le_of_mem hc),pq.to_le (zpowers_le_of_mem hy),?_⟩
  intro hcomm
  have hd : orderOf ⁅y,a⁆ ∣ orderOf y := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hcomm.commutatorElement_pow_left,pow_orderOf_eq_one,commutatorElement_one_left]
  have co := IsPGroup.coprime_card_of_ne _ _ hne P Q pp pq
  exact hne' (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes co
    (P.orderOf_dvd_natCard hc) (hd.trans (Q.orderOf_dvd_natCard hy))))

end Rel
