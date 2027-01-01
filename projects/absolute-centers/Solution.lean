module

public import ACProof.Subgroups
public import ACProof.Characters
public import ACProof.Roots
public import ACProof.Thin

@[expose] public section

/-!
# All finite abelian groups are completely L-realisable

Fasolă and Tărnăuceanu, Communications in Algebra 52 (2024), p. 1827.
The same semidirect product works for the three clauses.
-/

namespace AC

open SemidirectProduct

private def fixedCongr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    L G ≃* L H := by
  refine (e.subgroupMap (L G)).trans (MulEquiv.subgroupCongr ?_)
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply mem_L.mpr
    intro σ
    exact e.symm.injective (by
      change e.symm (σ (e x)) = e.symm (e x)
      rw [e.symm_apply_apply]
      exact mem_L.mp hx ((e.trans σ).trans e.symm))
  · intro hy
    refine ⟨e.symm y,mem_L.mpr fun σ => ?_,e.apply_symm_apply _⟩
    apply e.injective
    rw [e.apply_symm_apply]
    exact mem_L.mp hy ((e.symm.trans σ).trans e)

private theorem parity {B A : Type} [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (f : B →* A) (hf : ∀ b, f b = 1 ↔ b ^ Nat.card A = 1) :
    Odd (Nat.card B) ∨ 2 ∣ Nat.card A := by
  apply or_iff_not_imp_left.mpr
  intro h
  have hd := even_iff_two_dvd.mp (not_not.mp (mt Nat.not_even_iff_odd.mp h))
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have hpow : b ^ (Nat.card A * Nat.card A) = 1 := by
    rw [pow_mul, ← hf, map_pow]
    exact pow_card_eq_one'
  have ht := orderOf_dvd_of_pow_eq_one hpow
  rw [hb] at ht
  exact (Nat.prime_two.dvd_mul.mp ht).elim id id

/-- A cyclic normal factor of odd squarefree order and an abelian complement
of coprime order suffice for all three clauses. -/
theorem semidirect_answer (A : Type) [CommGroup A] [Finite A] :
    ∃ (N : Type) (_ : CommGroup N) (B : Type) (_ : CommGroup B) (φ : B →* MulAut N),
      Finite N ∧ Finite B ∧ IsCyclic N ∧ Odd (Nat.card N) ∧ Squarefree (Nat.card N) ∧
      (Nat.card N).Coprime (Nat.card B) ∧
      Nonempty (A ≃* L (N ⋊[φ] B)) ∧
      (∀ U : Subgroup A, ∃ K : Subgroup (N ⋊[φ] B), Nonempty (U ≃* L K)) ∧
      (∀ K : Subgroup (N ⋊[φ] B), ∃ U : Subgroup A, Nonempty (U ≃* L K)) := by
  obtain ⟨B,_,_,f,hsur,hf⟩ := roots A (Nat.card A) Nat.card_pos (fun a => pow_card_eq_one')
  obtain ⟨N,_,_,_,hp,hs,α,hi⟩ :=
    characters A (2 * Nat.card B) (Nat.mul_pos (by decide) Nat.card_pos)
  have ho := (hp.of_dvd_right (dvd_mul_right 2 (Nat.card B))).odd_of_right
  have hc := hp.of_dvd_right (dvd_mul_left (Nat.card B) 2)
  let H := N ⋊[α.comp f] B
  let ρ : H →* B := rightHom
  have realize (C : Subgroup B) (hC : Odd (Nat.card C) ∨ 2 ∣ Nat.card (C.map f)) :
      Nonempty (C.map f ≃* L (C.comap ρ)) := by
    have honto : Function.Surjective (ρ.subgroupComap C) := by
      intro c
      exact ⟨⟨inr c.val,show ρ (inr c.val) ∈ C from c.property⟩,Subtype.ext rfl⟩
    apply (compareSubgroup f α hi hc ho hs hf (C.comap ρ) C (ρ.subgroupComap C)
      (fun _ => rfl) honto).2 hC
    intro a
    change ρ (inl a) ∈ C
    exact C.one_mem
  refine ⟨N, inferInstance, B, inferInstance, α.comp f, inferInstance, inferInstance,
    inferInstance, ho, hs, hc, ?_, ?_, ?_⟩
  · have hmap : (⊤ : Subgroup B).map f = ⊤ := by
      rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr hsur]
    have hpar : Odd (Nat.card (⊤ : Subgroup B)) ∨
        2 ∣ Nat.card ((⊤ : Subgroup B).map f) := by
      rw [hmap, Nat.card_congr (Subgroup.topEquiv (G := B)).toEquiv,
        Nat.card_congr (Subgroup.topEquiv (G := A)).toEquiv]
      exact parity f hf
    have h := realize ⊤ hpar
    rw [hmap, Subgroup.comap_top] at h
    obtain ⟨e⟩ := h
    exact ⟨(Subgroup.topEquiv.symm.trans e).trans (fixedCongr Subgroup.topEquiv)⟩
  · intro U
    obtain ⟨C,rfl,hC⟩ := thin f hsur U
    exact ⟨C.comap ρ,realize C hC⟩
  · intro K
    let p := ρ.comp K.subtype
    exact (compareSubgroup f α hi hc ho hs hf K p.range p.rangeRestrict
      (fun _ => rfl) p.rangeRestrict_surjective).1

/-- The full conjecture, including both directions of the subgroup condition. -/
theorem answer (A : Type) [CommGroup A] [Finite A] : CompletelyRealisable A := by
  obtain ⟨N, _, B, _, φ, _, _, _, _, _, _, h⟩ := semidirect_answer A
  exact ⟨N ⋊[φ] B, inferInstance, Finite.of_equiv (N × B)
    SemidirectProduct.equivProd.symm, h⟩

end AC
