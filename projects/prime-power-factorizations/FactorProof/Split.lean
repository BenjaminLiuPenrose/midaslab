module

public import FactorProof.Base

@[expose] public section

noncomputable section

namespace Factor

/-- A split central extension of an elementary abelian group by a group of
order p is elementary abelian. Each element is a central factor times an
element in the image of the section. -/
theorem split_elementary {p : ℕ} [Fact p.Prime] {G Q : Type} [Group G] [Group Q]
    [Finite G] [Finite Q] (q : G →* Q) (hk : Nat.card q.ker = p)
    (hz : q.ker ≤ Subgroup.center G) (s : Sec q ⊤)
    (hc : ∀ a b : Q, a * b = b * a) (he : ∀ a : Q, a ^ p = 1) :
    (∀ a b : G, a * b = b * a) ∧ (∀ a : G, a ^ p = 1) := by
  let t : Q →* G := s.val.comp Subgroup.topEquiv.symm.toMonoidHom
  have ht (y : Q) : q (t y) = y := s.property (Subgroup.topEquiv.symm y)
  have decomp (x : G) : ∃ z ∈ q.ker, ∃ y : Q, x = z * t y := by
    refine ⟨x * (t (q x))⁻¹, ?_, q x, (inv_mul_cancel_right _ _).symm⟩
    exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, ht, mul_inv_cancel])
  have cen {z : G} (hz' : z ∈ q.ker) (x : G) : Commute x z :=
    Subgroup.mem_center_iff.mp (hz hz') x
  constructor
  · intro a b
    obtain ⟨u, hu, x, rfl⟩ := decomp a
    obtain ⟨v, hv, y, rfl⟩ := decomp b
    have tm : Commute (t x) (t y) := by
      change t x * t y = t y * t x
      rw [← map_mul, ← map_mul, hc]
    exact ((cen hu _).symm.mul_left ((cen hv _).mul_right tm)).eq
  · intro a
    obtain ⟨u, hu, x, rfl⟩ := decomp a
    have hpow : u ^ p = 1 := by
      rw [← hk]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : q.ker)))
    rw [(cen hu (t x)).symm.mul_pow, hpow, ← map_pow, he, map_one, one_mul]

/-- A subgroup of the same size as its full quotient image determines a section.
Only the restriction to that subgroup needs to be surjective. -/
theorem sec_of_lift {p : ℕ} [Fact p.Prime] {G Q : Type} [Group G] [Group Q]
    [Finite G] [Finite Q] (q : G →* Q) (_hs : Function.Surjective q)
    (_hk : Nat.card q.ker = p) (H : Subgroup G) (hm : H.map q = ⊤)
    (hc : Nat.card H = Nat.card Q) : Nonempty (Sec q ⊤) := by
  let f := q.comp H.subtype
  have hsur : Function.Surjective f := by
    intro y
    have h : y ∈ H.map q := by rw [hm]; exact Subgroup.mem_top _
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp h
    exact ⟨⟨x, hx⟩, rfl⟩
  let e := MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsur, hc⟩)
  exact ⟨⟨H.subtype.comp (e.symm.toMonoidHom.comp (⊤ : Subgroup Q).subtype),
    fun y => e.apply_symm_apply y⟩⟩

end Factor
