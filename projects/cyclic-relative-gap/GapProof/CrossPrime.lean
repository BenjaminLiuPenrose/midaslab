module

public import GapProof.CrossLower

@[expose] public section

namespace Gap.Cross

open Subgroup Finset
open scoped Pointwise Classical commutatorElement

variable {G : Type} [Group G] [Finite G] {p q : ℕ} [primeP : Fact p.Prime] [primeQ : Fact q.Prime]
    {P Q B R : Subgroup G}

omit [Finite G] in
/-- Once all cyclic subgroups of P are good, the action preserves each of them. -/
theorem normalizes (hn : Q ≤ normalizer P) (co : (Nat.card P).Coprime (Nat.card Q))
    (cq : IsCyclic Q) (good : AllGood P) (hr : R ≤ P) (cr : IsCyclic R) :
    Q ≤ normalizer R := by
  have perm := good R hr cr Q cq
  apply le_normalizer_iff.mpr
  intro y hy x hx
  have h1 := (le_normalizer_iff.mp hn) y hy x (hr hx)
  have hy' : y ∈ (R ⊔ Q : Subgroup G) := (le_sup_right : Q ≤ R ⊔ Q) hy
  have h2 : y * x * y⁻¹ ∈ ((R ⊔ Q : Subgroup G) : Set G) :=
    (R ⊔ Q : Subgroup G).mul_mem
      ((R ⊔ Q : Subgroup G).mul_mem hy' ((le_sup_left : R ≤ R ⊔ Q) hx))
      ((R ⊔ Q : Subgroup G).inv_mem hy')
  rw [sup_of_perm perm] at h2
  obtain ⟨u,hu,v,hv,e⟩ := Set.mem_mul.mp h2
  have vp : v ∈ P := (P.mul_mem_cancel_left (hr hu)).mp (e.symm ▸ h1)
  have v1 : v = 1 := disjoint_def.mp (disjoint_of_coprime_natCard co) vp hv
  rwa [← e,v1,mul_one]

/-- A smallest moved element has a nontrivial commutator of order p.
Coprimality ensures that this commutator is itself moved. -/
theorem prime_action (hne : p ≠ q) (hp : IsPGroup p P) (hq : IsPGroup q Q)
    (cq : IsCyclic Q) (hn : Q ≤ normalizer P) (act : ¬ Q ≤ centralizer (P : Set G))
    (good : AllGood P) :
    ∃ R ≤ P, Nat.card R = p ∧ Q ≤ normalizer R ∧ ¬ Q ≤ centralizer (R : Set G) := by
  classical
  let := Fintype.ofFinite G
  let s := univ.filter (fun x : G => x ∈ P ∧ ∃ y ∈ Q, ¬ Commute y x)
  have ex : s.Nonempty := by
    by_contra no
    apply act
    intro y hy
    exact mem_centralizer_iff.mpr fun x hx =>
      (show Commute y x from by
        by_contra ny
        exact no ⟨x,mem_filter.mpr ⟨mem_univ _,hx,y,hy,ny⟩⟩).symm.eq
  obtain ⟨x,hx,minimal⟩ := exists_min_image s orderOf ex
  obtain ⟨xp,y,yq,hxy⟩ := (mem_filter.mp hx).2
  have ne : x ≠ 1 := by
    rintro rfl
    exact hxy (Commute.one_right _)
  have pd : p ∣ orderOf x := by
    simpa only [orderOf_mk] using hp.dvd_orderOf (g := ⟨x,xp⟩) (fun h => ne (congrArg Subtype.val h))
  have yc : Commute y (x^p) := by
    by_contra h
    have hle := minimal (x^p) (mem_filter.mpr ⟨mem_univ _,P.pow_mem xp _,y,yq,h⟩)
    rw [orderOf_pow_of_dvd primeP.out.ne_zero pd] at hle
    exact (Nat.div_lt_self (orderOf_pos x) primeP.out.one_lt).not_ge hle
  have co := IsPGroup.coprime_card_of_ne _ _ hne P Q hp hq
  have sub := zpowers_le_of_mem xp
  have yn := normalizes hn co cq good sub inferInstance
  have hc : ⁅y,x⁆ ∈ zpowers x := by
    rw [commutatorElement_def]
    exact (zpowers x).mul_mem (le_normalizer_iff.mp yn y yq x (mem_zpowers x))
      ((zpowers x).inv_mem (mem_zpowers x))
  have commute : Commute x ⁅y,x⁆ := by
    exact congrArg Subtype.val (IsCyclic.commGroup.mul_comm
      (⟨x,mem_zpowers x⟩ : zpowers x) ⟨_,hc⟩)
  have e : ⁅y,x⁆ ^ p = 1 := by
    rw [commute.commutatorElement_pow_right,commutatorElement_eq_one_iff_commute]
    exact yc
  have he : orderOf ⁅y,x⁆ = p :=
    (primeP.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one e)).resolve_left
      (fun h => hxy (commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp h)))
  have hr := zpowers_le_of_mem (sub hc)
  refine ⟨zpowers ⁅y,x⁆,hr,(Nat.card_zpowers _).trans he,
    normalizes hn co cq good hr inferInstance,?_⟩
  intro h
  have hcomm : Commute y ⁅y,x⁆ :=
    Eq.symm (mem_centralizer_iff.mp (h yq) _ (mem_zpowers _))
  have hd : orderOf ⁅y,x⁆ ∣ orderOf y := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hcomm.commutatorElement_pow_left,pow_orderOf_eq_one,commutatorElement_one_left]
  have hone := Nat.eq_one_of_dvd_coprimes co (P.orderOf_dvd_natCard (sub hc))
    (hd.trans (Q.orderOf_dvd_natCard yq))
  exact primeP.out.ne_one (he.symm.trans hone)

end Gap.Cross
