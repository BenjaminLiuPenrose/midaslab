module
public import ExponentProof.Six

@[expose] public section
namespace Sharp
open Equiv Equiv.Perm Subgroup Monoid MulAction

theorem prime_exp {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact (Nat.Prime p)]
    (hp : p ∣ Nat.card G) : p ∣ exponent G := by
  obtain ⟨x,e⟩ := exists_prime_orderOf_dvd_card' p hp
  exact e ▸ order_dvd_exponent x

theorem point {H : Subgroup A} (hp : 5 ∣ exponent H) :
    6 ∣ Nat.card H ∨ ∃ s : Finset I, s.card = 5 ∧ H ≤ (alternatingGroup.ofSubtype s).range := by
  classical
  let : Fintype H := Fintype.ofFinite _
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 5 (hp.trans Group.exponent_dvd_nat_card)
  let f := ((g : A) : Perm I)
  have ho : orderOf f = 5 := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hg
  have hc : IsCycle f := isCycle_of_prime_order' (by rw [ho]; decide) (by rw [ho]; decide)
  have hs := hc.orderOf.symm.trans ho
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show f.support.card < (Finset.univ : Finset I).card by rw [hs]; decide)
  have he : f.support = Finset.univ.erase t :=
    Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_erase.mpr
      ⟨by rintro rfl; contradiction, Finset.mem_univ _⟩) (by simp [hs,I])
  by_cases fixed : ∀ x : H, x • t = t
  · refine Or.inr ⟨_,hs,?_⟩
    intro x hx
    rw [alternatingGroup.mem_range_ofSubtype_iff,he]
    intro i hi
    apply Finset.mem_erase.mpr
    exact ⟨fun e => (mem_support.mp hi) (e.symm ▸ fixed ⟨x,hx⟩),Finset.mem_univ _⟩
  push Not at fixed
  obtain ⟨x,hx⟩ := fixed
  have u : orbit H t = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y = t
    · subst y; exact ⟨1,one_smul _ _⟩
    have mov (z : I) (hz : z ≠ t) : f z ≠ z := mem_support.mp (by simp [he,hz])
    obtain ⟨n,_,_,en⟩ := (hc.sameCycle (mov _ hx) (mov _ hy)).exists_pow_eq f
    refine ⟨g^n * x,?_⟩
    change (g^n * x) • t = y
    rw [mul_smul]
    change (((((g^n : H) : A)) : Perm I) (x • t)) = y
    simpa only [Subgroup.coe_pow] using en
  left
  let : Fintype (orbit H t) := Fintype.ofFinite _
  let : Fintype (stabilizer H t) := Fintype.ofFinite _
  have hm := card_orbit_mul_card_stabilizer_eq_card_group H t
  simp only [← Nat.card_eq_fintype_card] at hm
  rw [u, Nat.card_congr (Equiv.Set.univ I), Nat.card_fin] at hm
  exact ⟨_,hm.symm⟩

theorem size5 {s : Finset I} (e : s.card = 5) :
    Nat.card (alternatingGroup s) = 60 ∧ IsSimpleGroup (alternatingGroup s) ∧
    exponent (alternatingGroup s) = 30 := by
  have h : Nat.card s = 5 := by simp [e]
  have : Nontrivial s := (Finite.one_lt_card_iff_nontrivial.mp (by omega))
  have c : Nat.card (alternatingGroup s) = 60 := by
    rw [nat_card_alternatingGroup,h]; decide
  refine ⟨c, alternatingGroup.isSimpleGroup h.ge, Nat.dvd_antisymm ?_ ?_⟩
  · rw [exponent_dvd_iff_forall_pow_eq_one]
    intro g
    rw [← orderOf_dvd_iff_pow_eq_one, ← Subgroup.orderOf_coe]
    exact exp5 _ (mem_alternatingGroup.mp g.property)
      ((Finset.card_le_univ _).trans (by simp [e]))
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 := prime_exp 2 (G := alternatingGroup s) (by rw [c]; decide)
  have h3 := prime_exp 3 (G := alternatingGroup s) (by rw [c]; decide)
  have h5 := prime_exp 5 (G := alternatingGroup s) (by rw [c]; decide)
  omega

theorem force {H : Subgroup A} (h : 20 ∣ exponent H) : H = ⊤ := by
  by_contra hn
  have hd : exponent H ∣ 30 := by
    rcases point ((show 5 ∣ 20 by decide).trans h) with h6|⟨s,hs,le⟩
    · have h20 := h.trans Group.exponent_dvd_nat_card
      have h60 : 60 ∣ Nat.card H := by omega
      have hi := H.index_mul_card
      rw [cardA] at hi
      apply small hn
      have m := Nat.mul_le_mul_left H.index (Nat.le_of_dvd Nat.card_pos h60)
      omega
    · have d := exponent_dvd_of_monoidHom (inclusion le) (inclusion_injective le)
      rwa [← exponent_eq_of_mulEquiv (MonoidHom.ofInjective alternatingGroup.ofSubtype_injective),
        (size5 hs).2.2] at d
  exact (by decide : ¬ 20 ∣ 30) (h.trans hd)

theorem no15 (H : Subgroup A) (h : exponent H = 15) : False := by
  rcases point (H := H) (by rw [h]; decide) with h6|⟨s,hs,le⟩
  · have d := prime_exp 2 ((show 2 ∣ 6 by decide).trans h6)
    rw [h] at d
    omega
  let f := alternatingGroup.ofSubtype s
  let j : H →* alternatingGroup s :=
    (MonoidHom.ofInjective (f := f) alternatingGroup.ofSubtype_injective).symm.toMonoidHom.comp
      (inclusion le)
  have ij : Function.Injective j :=
    (MonoidHom.ofInjective (f := f) alternatingGroup.ofSubtype_injective).symm.injective.comp
      (inclusion_injective le)
  obtain ⟨c,si,ex⟩ := size5 hs
  have ej := (exponent_eq_of_mulEquiv (MonoidHom.ofInjective ij)).symm.trans h
  have nt : j.range ≠ ⊤ := by
    intro t
    rw [t, exponent_eq_of_mulEquiv topEquiv,ex] at ej
    contradiction
  have d : 15 ∣ Nat.card j.range := ej ▸ Group.exponent_dvd_nat_card
  have hi := j.range.index_mul_card
  rw [c] at hi
  have m := Nat.mul_le_mul_left j.range.index (Nat.le_of_dvd Nat.card_pos d)
  have bad := (low_index nt).trans (Nat.factorial_le (show j.range.index ≤ 4 by omega))
  rw [c] at bad
  revert bad
  decide

end Sharp
