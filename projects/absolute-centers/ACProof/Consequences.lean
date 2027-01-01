module

public import ACProof.Shear

@[expose] public section

/-!
When the order of z is even, quotienting by the image of z forces
all d-th powers into one cyclic subgroup. Applying the shear lemma
to the square of z then bounds the remaining obstruction by two.
-/

namespace AC

theorem fixed_exception {G B : Type} [Group G] [Finite G] [CommGroup B] [Finite B]
    (π : G →* B) {m d : ℕ} (he : ∀ b : B, b ^ (d * m) = 1)
    (z : G) (hz : z ∈ Subgroup.center G) (ho : orderOf z = m) (hm : 2 ∣ m)
    (x : G) (hx : ∀ e : G ≃* G, e x = x) :
    (π x) ^ d ∈ Subgroup.zpowers (π z) ∧ (∃ b : B, b ^ m = (π x) ^ 2) ∧ (π x) ^ (2 * d) = 1 := by
  constructor
  · let S := Subgroup.zpowers (π z)
    let q := QuotientGroup.mk' S
    have hq : q (π z) = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    have hp : ∃ b : B ⧸ S, (q.comp π) z = b^2 :=
      ⟨1, by rw [MonoidHom.comp_apply, hq, one_pow]⟩
    obtain ⟨w,hw⟩ := fixed_dvd_general (q.comp π) z hz ho (Or.inr hp) x hx
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective S w
    have h : q ((π x) ^ d) = 1 := by
      rw [map_pow, show q (π x) = w^m from hw.symm, ← hy,
        ← pow_mul, Nat.mul_comm m d, ← map_pow, he, map_one]
    exact (QuotientGroup.eq_one_iff _).mp h
  · have ho' : orderOf (z^2) = m / 2 := by
      rw [orderOf_pow, ho, Nat.gcd_eq_right hm]
    have hp : ∃ b : B, π (z^2) = b^2 := ⟨π z, map_pow π z 2⟩
    obtain ⟨b,hb⟩ := fixed_dvd_general π (z^2) (Subgroup.pow_mem _ hz _) ho' (Or.inr hp) x hx
    have hb' : b^m = (π x)^2 := by
      rw [← hb, ← pow_mul, Nat.div_mul_cancel hm]
    refine ⟨⟨b,hb'⟩, ?_⟩
    rw [pow_mul, ← hb', ← pow_mul, Nat.mul_comm m d, he]

end AC
