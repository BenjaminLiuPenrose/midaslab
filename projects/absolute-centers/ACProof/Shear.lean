module

public import Mathlib

@[expose] public section

/-!
# Central shears and fixed elements

A character of the abelian image trivial on the nth powers takes values in
the nth roots of unity. View its values as powers of a central element z of
order n. A suitable power of the character defines a central shear, even
when the exponent is composite.
-/

namespace AC

private theorem shear_multiplier {q n t : ℕ} (hq : q.Prime) (hd : q ∣ n)
    (hn : n ≠ 0) (ht : Odd n ∨ 2 ∣ t) :
    ∃ k : ℕ, ¬ q ∣ k ∧ (t * k + 1).Coprime n := by
  let u := n / q ^ n.factorization q
  have hu : ¬ q ∣ u := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn)
  have hcop (k : ℕ) (hk : u ∣ k) (h : ¬ q ∣ t * k + 1) :
      (t * k + 1).Coprime n := by
    have hc := (hq.coprime_iff_not_dvd.mpr h).symm.pow_right (n.factorization q)
    have hu' : (t * k + 1).Coprime u := by
      obtain ⟨v, rfl⟩ := hk
      rw [mul_comm u v, ← mul_assoc, Nat.coprime_mul_right_add_left]
      exact Nat.coprime_one_left _
    simpa only [u, Nat.ordProj_mul_ordCompl_eq_self] using hc.mul_right hu'
  by_cases h : q ∣ t * u + 1
  · have hq2 : ¬ q ∣ 2 := by
      intro h'
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h'
      subst q
      rcases ht with ho | he
      · exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
      · exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left he u)).mp h)
    refine ⟨u * 2, fun h' => (hq.dvd_mul.mp h').elim hu hq2,
      hcop _ (dvd_mul_right _ _) ?_⟩
    intro h'
    have hz := Nat.dvd_sub (dvd_mul_of_dvd_left h 2) h'
    rw [← mul_assoc] at hz
    rw [show (t * u + 1) * 2 - (t * u * 2 + 1) = 1 by omega] at hz
    exact hq.not_dvd_one hz
  · exact ⟨u, hu, hcop u (dvd_refl _) h⟩

private theorem fixed_on_shear {G : Type} [Group G] [Finite G]
    (z : G) (hz : z ∈ Subgroup.center G)
    (f : G →* G) (hf : ∀ g, f g ∈ Subgroup.zpowers z)
    {t : ℕ} (ht : f z = z ^ t) (hc : (t + 1).Coprime (orderOf z))
    (x : G) (hx : ∀ e : G ≃* G, e x = x) : f x = 1 := by
  have hcen (g : G) : f g ∈ Subgroup.center G := Subgroup.zpowers_le.mpr hz (hf g)
  let s : G →* G := {
    toFun := fun g => g * f g
    map_one' := by simp
    map_mul' := by
      intro a b
      rw [map_mul, mul_assoc, ← mul_assoc b, Subgroup.mem_center_iff.mp (hcen a) b,
        mul_assoc, mul_assoc] }
  have hi : Function.Injective s := by
    rw [injective_iff_map_eq_one]
    intro g hg
    change g * f g = 1 at hg
    have hm : g ∈ Subgroup.zpowers z := by
      rw [mul_eq_one_iff_eq_inv.mp hg]
      exact Subgroup.inv_mem _ (hf g)
    have hfg : f g = g ^ t := by
      obtain ⟨r, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hm
      rw [map_pow, ht, ← pow_mul, ← pow_mul, mul_comm]
    have hpow : g ^ (t + 1) = 1 := by rw [pow_succ', ← hfg, hg]
    exact orderOf_eq_one_iff.mp ((hc.symm.of_dvd_left (orderOf_dvd_of_mem_zpowers hm)).eq_one_of_dvd
      (orderOf_dvd_of_pow_eq_one hpow))
  exact mul_eq_left.mp (show x * f x = x from
    hx (MulEquiv.ofBijective s (Finite.injective_iff_bijective.mp hi)))

/-- A fixed element maps to an nth power in every finite abelian image, provided
a central element of order n maps to a square if n is even. -/
theorem fixed_dvd_general {G B : Type} [Group G] [Finite G] [CommGroup B] [Finite B]
    (π : G →* B) {n : ℕ} (z : G) (hz : z ∈ Subgroup.center G) (ho : orderOf z = n)
    (hp : Odd n ∨ ∃ b : B, π z = b^2) (x : G) (hx : ∀ e : G ≃* G, e x = x) :
    ∃ b : B, b^n = π x := by
  have hn : n ≠ 0 := ho ▸ (orderOf_pos z).ne'
  let : NeZero n := ⟨hn⟩
  change π x ∈ (powMonoidHom (α := B) n).range
  rw [← CommGroup.forall_monoidHom_apply_eq_one_iff ℂ]
  intro χ hχ
  let ρ : B →* rootsOfUnity n ℂ := χ.codRestrict _ (fun b =>
    (mem_rootsOfUnity _ _).mpr (by rw [← map_pow]; exact hχ _ ⟨b, rfl⟩))
  let e : rootsOfUnity n ℂ ≃* Subgroup.zpowers z :=
    mulEquivOfCyclicCardEq (by rw [Complex.card_rootsOfUnity, Nat.card_zpowers, ho])
  let ψ : B →* G := (Subgroup.zpowers z).subtype.comp (e.toMonoidHom.comp ρ)
  have hm (b : B) : ψ b ∈ Subgroup.zpowers z := (e (ρ b)).property
  suffices h : ψ (π x) = 1 by
    have h' : e (ρ (π x)) = 1 := Subtype.ext h
    exact congrArg (fun a : rootsOfUnity n ℂ => a.val) ((e.map_eq_one_iff).mp h')
  by_contra h
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
  have hdn := hd.trans ((orderOf_dvd_of_mem_zpowers (hm (π x))).trans (dvd_of_eq ho))
  obtain ⟨t,ht,hpar⟩ : ∃ t : ℕ, ψ (π z) = z ^ t ∧ (Odd n ∨ 2 ∣ t) := by
    rcases hp with hodd | ⟨b,hb⟩
    · obtain ⟨t,ht⟩ := mem_powers_iff_mem_zpowers.mpr (hm (π z))
      exact ⟨t,ht.symm,Or.inl hodd⟩
    · obtain ⟨t,ht⟩ := mem_powers_iff_mem_zpowers.mpr (hm b)
      exact ⟨t*2, by rw [hb,map_pow,← ht,pow_mul], Or.inr (dvd_mul_left _ _)⟩
  obtain ⟨k,hk,hcop⟩ := shear_multiplier hq hdn hn hpar
  let f : G →* G := ψ.comp ((powMonoidHom k).comp π)
  have hf (g : G) : f g = ψ (π g) ^ k := by
    simp [f]
  have hfix := fixed_on_shear z hz f (fun g => by
    rw [hf]; exact Subgroup.pow_mem _ (hm _) _)
    (t := t*k) (by rw [hf, ht, pow_mul]) (by rw [ho]; exact hcop) x hx
  rw [hf] at hfix
  exact hk (hd.trans (orderOf_dvd_of_pow_eq_one hfix))

theorem fixed_dvd {G B : Type} [Group G] [Finite G] [CommGroup B] [Finite B]
    (π : G →* B) {p D : ℕ} [Fact p.Prime] (z : G) (hz : z ∈ Subgroup.center G)
    (ho : orderOf z = p^D) (hp : ∃ b : B, π z = b^p)
    (x : G) (hx : ∀ e : G ≃* G, e x = x) : ∃ b : B, b^(p^D) = π x := by
  apply fixed_dvd_general π z hz ho _ x hx
  by_cases h : p = 2
  · exact Or.inr (h ▸ hp)
  · exact Or.inl (((Fact.out : Nat.Prime p).odd_of_ne_two h).pow)

end AC
