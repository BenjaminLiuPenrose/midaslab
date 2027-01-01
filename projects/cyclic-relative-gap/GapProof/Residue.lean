module

public import GapProof.Components
public import GapProof.Odd

@[expose] public section

namespace Gap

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


variable {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)] [Group.IsNilpotent G]
variable {p : ℕ} [Fact p.Prime]

/-- Integral cyclic weights on a Sylow subgroup sum to zero modulo its prime. -/
theorem sylow_dvd (w : Subgroup G → ℚ) (hw : Rules w)
    (P : Sylow p G) (hbad : ¬ AllGood (P:Subgroup G)) :
    p ∣ (cyc (P:Subgroup G)).card := by
  let Q : Subgroup G := P
  let f (X : Subgroup G) : ℤ := if IsCyclic X then ⌊w X⌋ else 0
  have inv (g : G) (X : Subgroup G) : f (X.map (MulAut.conj g).toMonoidHom) = f X := by
    have iff := (X.equivMapOfInjective (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).isCyclic
    unfold f
    rw [hw.conj,← iff]
  have zero (X : Subgroup G) (h : X ≤ Q)
      (fix : ∀ g : Q, ∀ x ∈ X, (g:G)*x*(g:G)⁻¹ ∈ X) : f X = 0 := by
    have : X.Normal := fixed_normal P X h fix
    have good : Good X := fun _ _ => (Subgroup.set_mul_normal_comm _ _).symm
    unfold f
    split
    next c => rw [hw.good X c good,Int.floor_zero]
    next => rfl
  have eq (X : Subgroup G) (hx : X ∈ cyc Q) : ((⌊w X⌋ : ℤ) : ℚ) = w X := by
    obtain ⟨le,c⟩ := mem_cyc.mp hx
    by_cases h : Good X
    · rw [hw.good X c h]; simp
    rw [hw.maximal (P.isPGroup.to_le le) c h]
    simp
  have he : ∑ X ∈ Finset.univ.filter (fun X : Subgroup G => X ≤ Q), f X =
      ((cyc Q).card:ℤ) := by
    have hf : (∑ X ∈ Finset.univ.filter (fun X : Subgroup G => X ≤ Q), f X) =
        ∑ X ∈ cyc Q, ⌊w X⌋ := by
      unfold f cyc
      rw [← Finset.sum_filter, Finset.filter_filter]
    rw [hf]
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_sum,Finset.sum_congr rfl eq,Int.cast_natCast]
    have h := hw.total Q hbad
    unfold D at h
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact (sub_eq_zero.mp h).symm
  have a := orbit_zero Q Q P.isPGroup le_rfl (fun g x hx =>
    Q.mul_mem (Q.mul_mem g.property hx) (Q.inv_mem g.property)) f inv zero
  rw [he] at a
  exact_mod_cast a

/-- A noncyclic Sylow subgroup at an odd prime has two cyclic subgroups modulo p.
Thus a pair of cyclic subgroups inside it cannot violate permutability. -/
theorem odd_case (w : Subgroup G → ℚ) (hw : Rules w)
    (cc : ∀ H : Subgroup G, (cyc H).card = Nat.card {X : Subgroup H // IsCyclic X})
    (hp : p ≠ 2) (P : Sylow p G) (X Y : Subgroup G)
    (hx : X ≤ (P:Subgroup G)) (hy : Y ≤ (P:Subgroup G)) (cx : IsCyclic X) (cy : IsCyclic Y) :
    Perm X Y := by
  by_contra h
  have hn : ¬ IsCyclic (P:Subgroup G) := by
    intro hc
    have cm (x : G) (a : x ∈ X) (y : G) (b : y ∈ Y) : x*y=y*x :=
      congrArg (fun z : (P:Subgroup G) => (z:G))
        (IsCyclic.commGroup.mul_comm ⟨x,hx a⟩ ⟨y,hy b⟩)
    apply h
    apply Set.Subset.antisymm
    · rintro _ ⟨x,a,y,b,rfl⟩
      exact ⟨y,b,x,a,(cm x a y b).symm⟩
    · rintro _ ⟨y,b,x,a,rfl⟩
      exact ⟨x,a,y,b,cm x a y b⟩
  have dv := sylow_dvd w hw P (fun good => h (good X hx cx Y cy))
  rw [cc] at dv
  have d : p ∣ 2 := Nat.modEq_zero_iff_dvd.mp
    ((odd_card hp (P:Subgroup G) P.isPGroup hn).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp d)

end Gap
