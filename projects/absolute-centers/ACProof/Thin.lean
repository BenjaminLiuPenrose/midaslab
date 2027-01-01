module

public import Mathlib

@[expose] public section

namespace AC

/-- A minimal lift of a subgroup of odd order has odd order. Indeed,
squaring preserves its image, so squaring must be surjective on the lift. -/
theorem thin {A B : Type} [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (f : B →* A) (hf : Function.Surjective f) (U : Subgroup A) :
    ∃ C : Subgroup B, C.map f = U ∧ (Odd (Nat.card C) ∨ 2 ∣ Nat.card U) := by
  classical
  let S := {C : Subgroup B | C.map f = U}
  have hS : S.Nonempty := ⟨U.comap f, Subgroup.map_comap_eq_self_of_surjective hf U⟩
  obtain ⟨C,hC,hmin⟩ := (Set.toFinite S).exists_minimal hS
  change C.map f = U at hC
  refine ⟨C, hC, or_iff_not_imp_right.mpr ?_⟩
  intro hU
  have hc : (Nat.card U).Coprime 2 :=
    Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hU))
  let D := C.map (powMonoidHom 2)
  have hDC : D ≤ C := by
    rintro _ ⟨b,hb,rfl⟩
    exact C.pow_mem hb 2
  have him : D.map f = U := by
    refine le_antisymm ((Subgroup.map_mono hDC).trans_eq hC) ?_
    intro a ha
    obtain ⟨u,hu⟩ := (powCoprime hc).surjective (⟨a,ha⟩ : U)
    have hu' : (u : A)^2 = a := congrArg Subtype.val hu
    obtain ⟨b,hb,hbu⟩ := Subgroup.mem_map.mp (show (u : A) ∈ C.map f by rw [hC]; exact u.2)
    exact ⟨b^2, ⟨b,hb,rfl⟩, by rw [map_pow, hbu, hu']⟩
  have hCD : C ≤ D := hmin him hDC
  have hs : Function.Surjective (fun c : C ↦ c^2) := by
    intro c
    obtain ⟨b,hb,hbc⟩ := Subgroup.mem_map.mp (hCD c.2)
    exact ⟨⟨b,hb⟩, Subtype.ext hbc⟩
  apply Nat.not_even_iff_odd.mp
  intro he
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp he)
  have hc2 : c^2 = 1 := hc ▸ pow_orderOf_eq_one c
  have hc1 : c = 1 := Finite.injective_iff_surjective.mpr hs (hc2.trans (one_pow 2).symm)
  simp [hc1] at hc

/-- Cauchy's theorem transfers divisibility by two to the exponent. -/
theorem map_even {A B : Type} [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (f : B →* A) (C : Subgroup B) :
    2 ∣ Nat.card (C.map f) → 2 ∣ Monoid.exponent (C.map f) := by
  intro h
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 h
  exact ha ▸ Monoid.order_dvd_exponent a

end AC
