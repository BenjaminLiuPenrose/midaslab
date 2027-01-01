module

public import Overgroups.Obstructions
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

@[expose] public section

/-!
# From the first cohomology bound to complement classes

A complement to N records an N-coordinate for each element of a fixed
complement M. These coordinates form a 1-cocycle for conjugation of M on N.
Complements with equal classes are conjugate under N.
-/

namespace Overgroups
open Subgroup groupCohomology
open scoped IsMulCommutative

/-- The first cohomology estimate required for faithful irreducible actions.
The multiplicative abelian p-group is automatically elementary abelian
under the stated irreducibility condition. -/
def FaithfulH1Bound : Prop :=
  ∀ (M V : Type) [Group M] [Finite M] [CommGroup V] [Finite V]
    [Nontrivial V] [MulDistribMulAction M V] (p : ℕ), p.Prime → IsPGroup p V →
    (∀ m : M, (∀ v : V, m • v = v) → m = 1) →
    (∀ W : Subgroup V, (∀ (m : M) (v : V), v ∈ W → m • v ∈ W) → W = ⊥ ∨ W = ⊤) →
    Nat.card (H1 (Rep.ofMulDistribMulAction M V)) < Nat.card V

variable {G : Type} [Group G] {M N : Subgroup G} [N.Normal]

private abbrev conjugation (M N : Subgroup G) [N.Normal] : MulDistribMulAction M N :=
  MulDistribMulAction.compHom N ((MulAut.conjNormal : G →* MulAut N).comp M.subtype)

private theorem conj_faithful (hm : N.IsComplement' M)
    (hc : centralizer (N : Set G) = N) :
    let _ := conjugation M N
    ∀ m : M, (∀ v : N, m • v = v) → m = 1 := by
  intro _ m h
  have ht : (m : G) ∈ centralizer (N : Set G) := by
    intro x hx
    have he := congrArg Subtype.val (h ⟨x,hx⟩)
    change (m : G) * x * (m : G)⁻¹ = x at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  rw [hc] at ht
  exact Subtype.ext (Subgroup.disjoint_def.mp hm.disjoint ht m.property)

private theorem conj_irreducible
    (hi : ∀ U : Subgroup G, U ≤ N → M ≤ normalizer (U : Set G) → U = ⊥ ∨ U = N) :
    let _ := conjugation M N
    ∀ W : Subgroup N, (∀ (m : M) (v : N), v ∈ W → m • v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro _ W h
  have hn : M ≤ normalizer ((W.map N.subtype : Subgroup G) : Set G) := by
    apply le_normalizer_iff.mpr
    intro m hm v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact ⟨_, h ⟨m,hm⟩ x hx, rfl⟩
  rcases hi (W.map N.subtype) (map_subtype_le W) hn with h|h
  · left
    exact map_injective N.subtype_injective (h.trans (Subgroup.map_bot _).symm)
  · right
    exact map_injective N.subtype_injective (by rw [h,Subgroup.map_top,range_subtype])

variable [IsMulCommutative N]

private noncomputable def cocycle (M : Subgroup G) {K : Subgroup G} (h : N.IsComplement' K) :
    let _ := conjugation M N
    cocycles₁ (Rep.ofMulDistribMulAction M N) := by
  let _ := conjugation M N
  apply cocyclesOfIsMulCocycle₁ (f := fun x : M => h.toLeftFun x)
  intro x y
  let t := MulAut.conjNormal (x : G) (h.toLeftFun y) * h.toLeftFun x
  have he : (t : G)⁻¹ * ((x : G) * (y : G)) =
      ((h.toLeftFun x : G)⁻¹ * x) * ((h.toLeftFun y : G)⁻¹ * y) := by
    change ((x : G) * (h.toLeftFun y : G) * (x : G)⁻¹ * (h.toLeftFun x : G))⁻¹ * ((x : G) * (y : G)) = _
    group
  have hu : (t : G)⁻¹ * ((x : G) * (y : G)) ∈ K := by
    rw [he]
    exact K.mul_mem (h.inv_toLeftFun_mul_mem _) (h.inv_toLeftFun_mul_mem _)
  exact (congrArg h.leftQuotientEquiv (QuotientGroup.eq.mpr hu)).symm.trans
    (h.leftQuotientEquiv.apply_symm_apply t)


private noncomputable def hclass (M : Subgroup G) {K : Subgroup G} (h : N.IsComplement' K) :
    let _ := conjugation M N
    H1 (Rep.ofMulDistribMulAction M N) :=
  let _ := conjugation M N
  H1π _ (cocycle M h)

private theorem conjugate_of_class [Finite G] {K L : Subgroup G} (hm : N.IsComplement' M)
    (hk : N.IsComplement' K) (hl : N.IsComplement' L) (he : hclass M hk = hclass M hl) :
    ∃ n : N, K.map (MulAut.conj (n : G)).toMonoidHom = L := by
  let _ := conjugation M N
  have hf := (H1π_eq_iff (cocycle M hk) (cocycle M hl)).mp he
  obtain ⟨b, hb⟩ := isMulCoboundary₁_of_mem_coboundaries₁ (G := M) (M := N) _ hf
  let e := MulAut.conj ((b⁻¹ : N) : G)
  refine ⟨b⁻¹, Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨⟨n,m⟩, hnm⟩ := hm.2 x
    change (n : G) * (m : G) = x at hnm
    subst x
    have hc : hk.toLeftFun m = n⁻¹ := by
      have hu : ((n⁻¹ : N) : G)⁻¹ * (m : G) ∈ K := by
        change (n : G)⁻¹⁻¹ * (m : G) ∈ K
        rwa [inv_inv]
      exact (congrArg hk.leftQuotientEquiv (QuotientGroup.eq.mpr hu)).symm.trans
        (hk.leftQuotientEquiv.apply_symm_apply (n⁻¹))
    have hbm : MulAut.conjNormal (m : G) b / b = hk.toLeftFun m / hl.toLeftFun m := hb m
    rw [hc] at hbm
    have hid : (hl.toLeftFun m)⁻¹ = b⁻¹ * (n * MulAut.conjNormal (m : G) b) := by
      calc
        _ = n * ((n⁻¹) / hl.toLeftFun m) := by rw [div_eq_mul_inv]; group
        _ = _ := by rw [← hbm, div_eq_mul_inv, ← mul_assoc]; exact mul_comm _ _
    have hlm : ((hl.toLeftFun m : G)⁻¹ * (m : G)) ∈ L := hl.inv_toLeftFun_mul_mem _
    have eq : (hl.toLeftFun m : G)⁻¹ * (m : G) = e ((n : G) * (m : G)) := by
      change (((hl.toLeftFun m)⁻¹ : N) : G) * (m : G) = _
      rw [hid]
      change ((b : G)⁻¹ * ((n : G) * ((m : G) * (b : G) * (m : G)⁻¹))) * (m : G) =
        (b : G)⁻¹ * ((n : G) * (m : G)) * ((b : G)⁻¹)⁻¹
      group
    exact eq ▸ hlm
  · change Nat.card L ≤ Nat.card (K.map e.toMonoidHom)
    rw [Subgroup.card_map_of_injective e.injective,
      ← hl.symm.index_eq_card, hk.symm.index_eq_card]


/-- The inequality for Mathlib's first cohomology implies the required
complement-class bound. -/
theorem complement_classes_of_h1 (bound : FaithfulH1Bound) : ComplementClassBound := by
  classical
  intro G _ _ _ N M hN hc p hp hn hne hm hcent hi
  let _ := conjugation M N
  have : Nontrivial N :=
    Finite.one_lt_card_iff_nontrivial.mp (N.one_lt_card_iff_ne_bot.mpr hne)
  have hsmall := bound M N p hp hn (conj_faithful hm hcent) (conj_irreducible hi)
  let A := Rep.ofMulDistribMulAction M N
  have : Finite A := (inferInstance : Finite (Additive N))
  have : Finite (cocycles₁ A) :=
    Finite.of_injective (Subtype.val : cocycles₁ A → M → Additive N) Subtype.val_injective
  have : Finite (H1 A) := by
    refine Finite.of_surjective (fun x : cocycles₁ A => H1π A x) ?_
    intro x
    induction x using H1_induction_on with
    | _ y => exact ⟨y, rfl⟩
  let C := {K : Subgroup G // N.IsComplement' K}
  let f : C → H1 A := fun K => hclass M K.property
  let r : Set.range f → C := fun y => y.property.choose
  let s : Set.range f → Subgroup G := fun y => (r y).val
  refine ⟨Set.range s, ?_, ?_⟩
  · have h₁ := Nat.card_le_card_of_surjective (Set.rangeFactorization s)
      Set.rangeFactorization_surjective
    have h₂ := Nat.card_le_card_of_injective
      (Subtype.val : Set.range f → H1 A) Subtype.val_injective
    exact h₁.trans_lt (h₂.trans_lt hsmall)
  · intro K hK
    let y := Set.rangeFactorization f ⟨K,hK⟩
    have he : f (r y) = y.val := y.property.choose_spec
    exact ⟨s y, ⟨y,rfl⟩, conjugate_of_class hm (r y).property hK he⟩

/-- Reduction to the first cohomology estimate and the case with no
nontrivial abelian normal subgroups. -/
theorem tracey_of_h1 (bound : FaithfulH1Bound) (na : NonabelianGeneration) : Tracey :=
  tracey_of_obstructions (complement_classes_of_h1 bound) na

end Overgroups
