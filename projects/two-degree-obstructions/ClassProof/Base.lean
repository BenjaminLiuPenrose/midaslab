module

public import ClassProof.Score

@[expose] public section

namespace Rel

open scoped Pointwise Classical
open MulAction

/-- In a finite p-group action, invariant integer weights vanishing on the
fixed points give a total weight divisible by p. -/
theorem weighted_orbit_sum {A Ω : Type} [Group A] [Fintype Ω] [MulAction A Ω]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p A) (f : Ω → ℤ)
    (hinv : ∀ g : A, ∀ x : Ω, f (g • x) = f x)
    (hzero : ∀ x : Ω, (∀ g : A, g • x = x) → f x = 0) :
    (p : ℤ) ∣ ∑ x, f x := by
  rw [← Finset.sum_fiberwise Finset.univ (@Quotient.mk'' Ω (orbitRel A Ω)) f]
  apply Finset.dvd_sum
  intro q
  refine Quotient.inductionOn' q ?_
  intro x _
  have he : Finset.univ.filter (fun y : Ω =>
      (Quotient.mk'' y : Quotient (orbitRel A Ω)) = Quotient.mk'' x) =
      (orbit A x).toFinset := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq'',
      orbitRel_apply, Set.mem_toFinset]
  rw [he]
  have hs : ∑ y ∈ (orbit A x).toFinset, f y =
      ∑ _y ∈ (orbit A x).toFinset, f x := by
    apply Finset.sum_congr rfl
    intro y hy
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (Set.mem_toFinset.mp hy)
    exact hinv g x
  rw [hs, Finset.sum_const, Set.toFinset_card, nsmul_eq_mul]
  obtain ⟨k,hk⟩ := hp.card_orbit x
  rw [Nat.card_eq_fintype_card] at hk
  cases k with
  | zero =>
    rw [pow_zero] at hk
    have hz := hzero x (mem_fixedPoints.mp (mem_fixedPoints_iff_card_orbit_eq_one.mpr hk))
    rw [hz, mul_zero]
    exact dvd_zero _
  | succ k =>
    rw [hk]
    exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (dvd_pow_self _ (by omega))) _

/-- Apply the weighted orbit count to subgroups inside a P-invariant subgroup N. -/
theorem orbit_zero {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    {p : ℕ} [Fact p.Prime] (P N : Subgroup G) (hp : IsPGroup p P)
    (hn : N ≤ P)
    (hi : ∀ g : P, ∀ x ∈ N, (g:G)*x*(g:G)⁻¹ ∈ N)
    (w : Subgroup G → ℤ)
    (hw : ∀ g : G, ∀ X : Subgroup G, w (X.map (MulAut.conj g).toMonoidHom) = w X)
    (hz : ∀ X ≤ P, (∀ g : P, ∀ x ∈ X, (g:G)*x*(g:G)⁻¹ ∈ X) → w X = 0) :
    (p:ℤ) ∣ ∑ X ∈ Finset.univ.filter (fun X : Subgroup G => X ≤ N), w X := by
  let : MulAction P (Subgroup G) :=
    MulAction.compHom (Subgroup G) (MulAut.conj.comp P.subtype)
  have hsm : ∀ g : P, ∀ X : Subgroup G, X ≤ N → g • X ≤ N := by
    intro g X hX
    change X.map (MulAut.conj (g : G)).toMonoidHom ≤ N
    exact Subgroup.map_le_iff_le_comap.mpr fun x hx => hi g x (hX hx)
  rw [Finset.sum_filter]
  refine weighted_orbit_sum hp (fun X : Subgroup G => if X ≤ N then w X else 0) ?_ ?_
  · intro g X
    have iff_le : g • X ≤ N ↔ X ≤ N :=
      ⟨fun h => by simpa only [inv_smul_smul] using hsm g⁻¹ (g • X) h, hsm g X⟩
    have eq : w (g • X) = w X := hw (g : G) X
    simp only [iff_le, eq]
  · intro X hX
    split
    next hx =>
      apply hz X (hx.trans hn)
      intro g x h
      have hv : (g : G) * x * (g : G)⁻¹ ∈ g • X :=
        Subgroup.mem_map_of_mem (MulAut.conj (g : G)).toMonoidHom h
      rwa [hX g] at hv
    next => rfl

end Rel
