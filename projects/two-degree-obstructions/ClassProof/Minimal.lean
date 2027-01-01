module

public import ClassProof.Moved

@[expose] public section
namespace Rel

open Subgroup Finset
open scoped Pointwise Classical commutatorElement
variable {G : Type} [Group G] [Finite G] {p q : ℕ} [primeP : Fact p.Prime] [primeQ : Fact q.Prime]

/-- Minimize the order in a p-group while retaining a failure of commutation. -/
theorem min_moved (P : Subgroup G) (hp : IsPGroup p P) {x y : G} (hx : x ∈ P)
    (fail : ¬ Commute y x) :
    ∃ a ∈ P, ¬ Commute y a ∧ Commute y (a^p) := by
  let := Fintype.ofFinite G
  let s := univ.filter (fun a : G => a ∈ P ∧ ¬ Commute y a)
  obtain ⟨a,ha,minimal⟩ := exists_min_image s orderOf
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,fail⟩⟩
  obtain ⟨ap,hya⟩ := (mem_filter.mp ha).2
  refine ⟨a,ap,hya,?_⟩
  have ne : a ≠ 1 := by
    rintro rfl
    exact hya (Commute.one_right _)
  have pd : p ∣ orderOf a := by
    simpa only [orderOf_mk] using hp.dvd_orderOf (g := ⟨a,ap⟩) (fun h => ne (congrArg Subtype.val h))
  by_contra h
  have hle := minimal (a^p) (mem_filter.mpr ⟨mem_univ _,P.pow_mem ap _,h⟩)
  rw [orderOf_pow_of_dvd primeP.out.ne_zero pd] at hle
  exact (Nat.div_lt_self (orderOf_pos a) primeP.out.one_lt).not_ge hle

/-- A coprime action descends to a moved element of prime order.
The acting element can be chosen so its q-th power centralizes that element. -/
theorem minimal_action (hne : p ≠ q) (P Q : Subgroup G) (hp : IsPGroup p P) (hq : IsPGroup q Q)
    (stable : ∀ X ≤ P, Q ≤ normalizer (X : Set G))
    {a b : G} (ap : a ∈ P) (bq : b ∈ Q) (fail : ¬ Commute b a) :
    ∃ x ∈ P, ∃ y ∈ Q, orderOf x = p ∧ ¬ Commute y x ∧ Commute (y^q) x := by
  obtain ⟨x,xp,hxy,yc⟩ := min_moved P hp ap fail
  have co := IsPGroup.coprime_card_of_ne _ _ hne P Q hp hq
  have sub := zpowers_le_of_mem xp
  have yn := stable _ sub
  have hc : ⁅b,x⁆ ∈ zpowers x := by
    rw [commutatorElement_def]
    exact (zpowers x).mul_mem (le_normalizer_iff.mp yn b bq x (mem_zpowers x))
      ((zpowers x).inv_mem (mem_zpowers x))
  have commute : Commute x ⁅b,x⁆ := by
    exact congrArg Subtype.val (IsCyclic.commGroup.mul_comm
      (⟨x,mem_zpowers x⟩ : zpowers x) ⟨_,hc⟩)
  have e : ⁅b,x⁆ ^ p = 1 := by
    rw [commute.commutatorElement_pow_right,commutatorElement_eq_one_iff_commute]
    exact yc
  have he : orderOf ⁅b,x⁆ = p :=
    (primeP.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one e)).resolve_left
      (fun h => hxy (commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp h)))
  have moved : ¬ Commute b ⁅b,x⁆ := by
    intro hcomm
    have hd : orderOf ⁅b,x⁆ ∣ orderOf b := by
      apply orderOf_dvd_of_pow_eq_one
      rw [hcomm.commutatorElement_pow_left,pow_orderOf_eq_one,commutatorElement_one_left]
    have hone := Nat.eq_one_of_dvd_coprimes co (P.orderOf_dvd_natCard (sub hc))
      (hd.trans (Q.orderOf_dvd_natCard bq))
    exact primeP.out.ne_one (he.symm.trans hone)
  obtain ⟨y,yq,hy,hyq⟩ := min_moved Q hq bq (fun h => moved h.symm)
  exact ⟨_,sub hc,y,yq,he,fun h => hy h.symm,hyq.symm⟩

end Rel
