module

public import ACProof.Base
public import ACProof.Consequences
public import ACProof.Exception
public import ACProof.Gcd

@[expose] public section

namespace AC

variable {G C A : Type} [Group G] [Finite G] [CommGroup C] [Finite C] [CommGroup A] [Finite A]

omit [Finite C] [Finite A] in
/-- Taking f of any nth root is well-defined. -/
private theorem transport {T : Type} [Group T] (u : T →* C) (f : C →* A) (n : ℕ)
    (hf : ∀ c : C, f c = 1 ↔ c^n = 1) (h : ∀ x, ∃ b : C, b^n = u x) :
    ∃ g : T →* A, ∀ x c, g x = f c ↔ u x = c^n := by
  have eq (b c : C) : f b = f c ↔ b^n = c^n := by
    rw [← div_eq_one, ← map_div, hf, div_pow, div_eq_one]
  choose b hb using h
  let g : T →* A := {
    toFun := fun x => f (b x)
    map_one' := (hf _).mpr ((hb 1).trans (map_one u))
    map_mul' := fun x y => by
      rw [← map_mul, eq, hb, map_mul, mul_pow, hb, hb]
  }
  exact ⟨g, fun x c => (eq (b x) c).trans (by rw [hb])⟩

/-- Control even the exceptional involution in the fixed subgroup. -/
theorem control (π : G →* C) (f : C →* A) (n : ℕ)
    (hna : n = Nat.card A) (hf : ∀ c : C, f c = 1 ↔ c^n = 1)
    (hin : Function.Injective (π.comp (L G).subtype))
    (hl : ∀ c, f c = 1 → ∃ z : G, π z = c ∧ z ∈ Subgroup.center G ∧ orderOf z = orderOf c) :
    (∃ j : L G →* A, Function.Injective j) ∧
    ((Odd (Nat.card C) ∨ 2 ∣ Nat.card f.range) →
      (∀ c, ∃ z : L G, π z.val = c^n) → Nonempty (f.range ≃* L G)) := by
  obtain ⟨d,t,w,he,ht,hw,hpow,hd,hodd⟩ :=
    power_parameters f n (hna.symm ▸ Nat.card_pos) hf
  have hfw : f (w^d) = 1 := by
    rw [hf, ← orderOf_dvd_iff_pow_eq_one, hw]
    exact ht
  obtain ⟨z,hz,hzc,hzo⟩ := hl _ hfw
  rw [hw] at hzo
  let u := π.comp (L G).subtype
  by_cases good : Odd t ∨ 2 ∣ d
  · have hsq : Odd t ∨ ∃ b : C, π z = b^2 := by
      rcases good with ho | ⟨j,hj⟩
      · exact .inl ho
      · exact .inr ⟨w^j, by rw [hz, hj, mul_comm, pow_mul]⟩
    have hroot (x : L G) : ∃ b, b^n = u x := by
      obtain ⟨c,hc⟩ := fixed_dvd_general π z hzc hzo hsq x.val (mem_L.mp x.property)
      obtain ⟨b,hb⟩ := hpow c
      exact ⟨b,hb.trans hc⟩
    obtain ⟨g,hg⟩ := transport u f n hf hroot
    have hi : Function.Injective g := by
      intro x y hxy
      obtain ⟨c,hc⟩ := hroot y
      exact hin (((hg x c).mp (hxy.trans ((hg y c).mpr hc.symm))).trans hc)
    refine ⟨⟨g,hi⟩,fun _ back => ?_⟩
    have hr : g.range = f.range := by
      ext a
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨c,hc⟩ := hroot x
        exact ⟨c, ((hg x c).mpr hc.symm).symm⟩
      · rintro ⟨c,rfl⟩
        obtain ⟨x,hx⟩ := back c
        exact ⟨x, (hg x c).mpr hx⟩
    exact ⟨((MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hr)).symm⟩
  · have ht2 : 2 ∣ t := by
      have : ¬Odd t := fun h => good (.inl h)
      rw [Nat.odd_iff] at this
      omega
    have hdo : Odd d := by
      have : ¬2 ∣ d := fun h => good (.inr h)
      rw [Nat.odd_iff]
      omega
    have haux (x : L G) := fixed_exception π he z hzc hzo ht2 x.val (mem_L.mp x.property)
    have hroot (x : L G) : ∃ b, b^n = ((powMonoidHom 2).comp u) x := by
      obtain ⟨c,hc⟩ := (haux x).2.1
      obtain ⟨b,hb⟩ := hpow c
      exact ⟨b,hb.trans hc⟩
    obtain ⟨g,hg⟩ := transport _ f n hf hroot
    have hker (x : L G) : g x = 1 ↔ (u x)^2 = 1 := by
      simpa using hg x 1
    refine ⟨extra_two u hin d hdo (hna ▸ (dvd_trans ht2 ht) : 2 ∣ Nat.card A) (π z)
      (fun x => (haux x).1) (fun x => (haux x).2.2) g hker, ?_⟩
    intro h
    exact (good (h.imp hodd hd)).elim

end AC
