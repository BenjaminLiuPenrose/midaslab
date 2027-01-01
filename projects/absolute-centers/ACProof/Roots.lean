module

public import Mathlib

@[expose] public section

/-!
For each cyclic factor of order d, enlarge its order to nd and reduce modulo d.
The resulting map has kernel exactly the subgroup annihilated by n.
-/

namespace AC

private theorem roots_cyclic (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    ∃ f : Multiplicative (ZMod (n*d)) →* Multiplicative (ZMod d),
      Function.Surjective f ∧ (∀ b, f b = 1 ↔ b^n = 1) := by
  let φ := ZMod.castHom (Nat.dvd_mul_left d n) (ZMod d)
  let : NeZero (n*d) := ⟨(Nat.mul_pos hn hd).ne'⟩
  refine ⟨AddMonoidHom.toMultiplicative φ.toAddMonoidHom, ?_, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective (Nat.dvd_mul_left d n) y.toAdd
    exact ⟨Multiplicative.ofAdd x, congrArg Multiplicative.ofAdd hx⟩
  · intro b
    change φ b.toAdd = 0 ↔ n • b.toAdd = 0
    rw [← ZMod.natCast_zmod_val b.toAdd, map_natCast, ZMod.natCast_eq_zero_iff,
        nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, Nat.mul_dvd_mul_iff_left hn]

/-- A finite abelian group of exponent dividing n admits a finite abelian cover
whose kernel is exactly the n-torsion subgroup of the cover. -/
theorem roots (A : Type) [CommGroup A] [Finite A] (n : ℕ) (hn : 0 < n)
    (_he : ∀ a : A, a^n = 1) :
    ∃ (B : Type) (_ : CommGroup B), Finite B ∧ ∃ f : B →* A,
      Function.Surjective f ∧ (∀ b : B, f b = 1 ↔ b^n = 1) := by
  classical
  -- The construction itself works for any positive n.
  obtain ⟨ι, _, d, hd, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let : ∀ i, NeZero (n*d i) := fun i ↦ ⟨(Nat.mul_pos hn (Nat.zero_lt_of_lt (hd i))).ne'⟩
  choose f hs hk using fun i ↦ roots_cyclic n (d i) hn (Nat.zero_lt_of_lt (hd i))
  refine ⟨(i : ι) → Multiplicative (ZMod (n*d i)), inferInstance, inferInstance,
    e.symm.toMonoidHom.comp (MonoidHom.piMap f), ?_, ?_⟩
  · apply e.symm.surjective.comp
    intro y
    choose x hx using fun i ↦ hs i (y i)
    exact ⟨x, funext hx⟩
  · intro b
    change e.symm ((MonoidHom.piMap f) b) = 1 ↔ _
    rw [e.symm.map_eq_one_iff, funext_iff, funext_iff (f := b^n)]
    exact forall_congr' fun i ↦ hk i (b i)

end AC
