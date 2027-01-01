module

public import Overgroups.Solvable
public import Overgroups.Fiber
public import Overgroups.Distinct
public import Overgroups.Action
public import Overgroups.Noncentral

@[expose] public section

/-!
# Generators of a solvable minimally transitive permutation group

Minimal transitivity means no proper subgroup multiplied by the point
stabilizer covers the group. The stabilizer need not be normal.
-/

namespace Overgroups
open Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

/-- In the coset action on G/X every transitive subgroup containing N is G. -/
def RigidOver (N X : Subgroup G) : Prop :=
  ∀ U : Subgroup G, N ≤ U → (∀ g : G, ∃ x ∈ X, g * x⁻¹ ∈ U) → U = ⊤

omit [Finite G] in
theorem rigid_image (N X R : Subgroup G) [R.Normal] (h : RigidOver N X) :
    RigidOver (N.map (QuotientGroup.mk' R)) (X.map (QuotientGroup.mk' R)) := by
  let q := QuotientGroup.mk' R
  intro U hU hu
  have he : U.comap q = ⊤ := by
    apply h _ (map_le_iff_le_comap.mp hU)
    intro g
    obtain ⟨_, ⟨x,hx,rfl⟩, hx'⟩ := hu (q g)
    refine ⟨x,hx, ?_⟩
    change q (g * x⁻¹) ∈ U
    rw [map_mul, map_inv]
    exact hx'
  rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective R) U]
  exact (congrArg (Subgroup.map q) he).trans
    ((Subgroup.map_top q).trans (MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective R)))

omit [Finite G] in
theorem rigid_enlarge (H N : Subgroup G) [N.Normal] (h : RigidOver ⊥ H) :
    RigidOver N (H ⊔ N) := by
  intro U hU hu
  apply h U bot_le
  intro g
  obtain ⟨x, hx, hxu⟩ := hu g
  have hmem : x ∈ (↑(N ⊔ H) : Set G) := by rw [sup_comm]; exact hx
  rw [normal_mul] at hmem
  obtain ⟨n, hn, y, hy, rfl⟩ := hmem
  exact ⟨y, hy, by simpa [mul_assoc] using U.mul_mem hxu (hU hn)⟩

omit [Finite G] in
theorem min_image (N R : Subgroup G) [N.Normal] [R.Normal]
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (U : Subgroup (G ⧸ R)) (hu : U.Normal) (hle : U ≤ N.map (QuotientGroup.mk' R)) :
    U = ⊥ ∨ U = N.map (QuotientGroup.mk' R) := by
  let q := QuotientGroup.mk' R
  have he : (N ⊓ U.comap q).map q = U := by
    refine le_antisymm (map_le_iff_le_comap.mpr inf_le_right) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hle hy
    exact ⟨x, ⟨hx,hy⟩, rfl⟩
  rcases hmin (N ⊓ U.comap q) inferInstance inf_le_left with h|h
  · left
    rw [← he, h, Subgroup.map_bot]
  · right
    exact he.symm.trans (congrArg (Subgroup.map q) h)

omit [Finite G] in
theorem quotient_index (X R : Subgroup G) [R.Normal] :
    (X.map (QuotientGroup.mk' R)).index = (X ⊔ R).index := by
  rw [index_map, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective R),
    index_top, mul_one, QuotientGroup.ker_mk']

theorem quotient_smaller (R : Subgroup G) [R.Normal] (hr : R ≠ ⊥) :
    Nat.card (G ⧸ R) < Nat.card G := by
  rw [R.card_eq_card_quotient_mul_card_subgroup]
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left ((R.one_lt_card_iff_ne_bot).mpr hr)
    (Nat.card_pos (α := G ⧸ R))

theorem cardinal_by_fibers {W Y : Type} [Finite W] (f : W → Y)
    (n : ℕ) (hc : ∀ y ∈ Set.range f, Nat.card {w // f w = y} ≤ n) :
    Nat.card W ≤ Nat.card (Set.range f) * n := by
  classical
  let r : W → Set.range f := Set.rangeFactorization f
  let := Fintype.ofFinite (Set.range f)
  have h (y : Set.range f) : Nat.card {w // r w = y} ≤ n := by
    let j : {w // r w = y} → {w // f w = y.val} :=
      fun w => ⟨w.val, congrArg Subtype.val w.property⟩
    exact (Nat.card_le_card_of_injective j (fun _ _ h => Subtype.ext
      (congrArg (fun x : {w // f w = y.val} => x.val) h))).trans (hc _ y.property)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv r).symm, Nat.card_sigma]
  exact (Finset.sum_le_sum (fun y _ => h y)).trans_eq (by simp [Nat.card_eq_fintype_card])

/-- A second restriction costs one p in the index. -/
theorem restriction_drop (N X A R : Subgroup G)
    [N.Normal] [A.Normal] [R.Normal] {p : ℕ} (hp : p.Prime) (hn : IsPGroup p N)
    (hx : N ≤ X) (hs : RigidOver N X)
    (hr : N ⊔ R = A) (hd : Disjoint N R)
    (hu : ∃ U : Subgroup G, N ≤ U ∧ U ≠ ⊤ ∧ U ⊔ A = ⊤ ∧ N.relIndex A = Nat.card N) :
    (X ⊔ R).index.factorization p < X.index.factorization p := by
  obtain ⟨U, hnU, hne, hUA, hsize⟩ := hu
  have hR : IsPGroup p R := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨d,h⟩ := IsPGroup.iff_card.mp hn
    have hc := N.relIndex_mul_card R
    rw [hd.eq_bot, card_bot, mul_one, ← relIndex_sup_left, hr, hsize, h] at hc
    exact IsPGroup.of_card hc.symm
  apply exponent_drop X R hp hR
  intro hrX
  have hAX : A ≤ X := hr ▸ sup_le hx hrX
  apply hne
  apply hs _ hnU
  intro g
  have hmem : g ∈ ((U ⊔ A : Subgroup G) : Set G) := by rw [hUA]; exact mem_top _
  rw [mul_normal] at hmem
  obtain ⟨u,hu,a,ha,rfl⟩ := hmem
  exact ⟨a,hAX ha,by simpa using hu⟩

omit [Finite G] in
private theorem top_complement_count (N : Subgroup G) (h : N = ⊤) :
    Nat.card {M : Subgroup G // N.IsComplement' M} ≤ 1 := by
  subst N
  have ht (M : {M : Subgroup G // (⊤ : Subgroup G).IsComplement' M}) : M.val = ⊥ := by
    have he := M.property.disjoint.eq_bot
    rwa [top_inf_eq] at he
  have : Subsingleton {M : Subgroup G // (⊤ : Subgroup G).IsComplement' M} :=
    ⟨fun a b => Subtype.ext ((ht a).trans (ht b).symm)⟩
  simp


/-- In the central case, quotient by the restriction of the chosen complement
to A. A choice of more than one restriction lowers the p-valuation. -/
private theorem count_central (N A X : Subgroup G) [N.Normal] [A.Normal]
    [IsMulCommutative N] {p : ℕ} (hp : p.Prime) (hn : IsPGroup p N)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (hx : N ≤ X) (hs : RigidOver N X) (ha : N < A)
    (hamin : ∀ U : Subgroup G, U.Normal → N ≤ U → U ≤ A → U = N ∨ U = A)
    (hcen : A ≤ Subgroup.centralizer (N : Set G))
    (ih : ∀ R : Subgroup G, ∀ [_hr : R.Normal], R ≠ ⊥ →
      Nat.card {M : Subgroup (G ⧸ R) // (N.map (QuotientGroup.mk' R)).IsComplement' M} ≤
        Nat.card N ^ ((X ⊔ R).index.factorization p + 1)) :
    Nat.card {M : Subgroup G // N.IsComplement' M} ≤ Nat.card N ^ (X.index.factorization p + 1) := by
  let f := fun M : {M : Subgroup G // N.IsComplement' M} => A ⊓ M.val
  obtain ⟨hcount,hdiv⟩ := count_restrictions N A hmin ha hamin hcen
  let k := Nat.card (Set.range f)
  let d := if 1 < k then 1 else 0
  let b := X.index.factorization p + 1 - d
  have hk : k ≤ Nat.card N ^ d := by
    dsimp [d]
    split
    · rw [pow_one]
      exact hcount
    · rw [pow_zero]
      omega
  have hb : d + b = X.index.factorization p + 1 := by
    unfold b d
    split <;> omega
  refine (cardinal_by_fibers f (Nat.card N ^ b) ?_).trans
    ((Nat.mul_le_mul_right _ hk).trans_eq (by rw [← pow_add, hb]))
  intro R hR
  obtain ⟨hRn,hRne,hr,hd⟩ := restriction_fiber N A ha hcen R hR
  refine (restriction_inj N A R).trans ((ih R hRne).trans
    (Nat.pow_le_pow_right Nat.card_pos ?_))
  dsimp [b, d]
  split
  · rename_i hm
    have hlt := restriction_drop N X A R hp hn hx hs hr hd (hdiv hm)
    omega
  · have hle := (Nat.factorization_le_iff_dvd (X ⊔ R).index_ne_zero X.index_ne_zero).mpr
      (Subgroup.index_dvd_of_le le_sup_left) p
    omega


/-- Bound all complements, including those that do not contain the stabilizer.
The condition on X is inherited under epimorphisms. -/
theorem rigid_complement_count [Group.IsSolvable G] (N X : Subgroup G) [N.Normal]
    [IsMulCommutative N] {p : ℕ} (hp : p.Prime) (hn : IsPGroup p N)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (hx : N ≤ X) (hs : RigidOver N X) :
    Nat.card {M : Subgroup G // N.IsComplement' M} ≤ Nat.card N ^ (X.index.factorization p + 1) := by
  classical
  generalize hcard : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases ht : N = ⊤
    · exact (top_complement_count N ht).trans (Nat.one_le_pow _ _ Nat.card_pos)
    obtain ⟨A,q,r,hA,ha,hq,hr,hamin⟩ := above_minimal N ht
    by_cases hcen : A ≤ centralizer (N : Set G)
    · apply count_central N A X hp hn hmin hx hs ha hamin hcen
      intro R hR hne
      let π := QuotientGroup.mk' R
      have hlt : Nat.card (G ⧸ R) < n := (quotient_smaller R hne).trans_eq hcard
      have hk := ih _ hlt (N.map π) (X.map π) (hn.map π) (min_image N R hmin)
        (map_mono hx) (rigid_image N X R hs) rfl
      rw [quotient_index] at hk
      exact hk.trans (Nat.pow_le_pow_left (Nat.le_of_dvd Nat.card_pos (N.card_map_dvd π)) _)
    · exact (count_noncentral N A hp hn hmin ha hq hr hcen).trans
        (Nat.le_self_pow (by omega) _)


/-- A solvable group with no proper subgroup transitive on G/H is generated
by a tuple of length b+1 whenever every prime valuation of [G:H] is at most b. -/
theorem rigid_generators [Group.IsSolvable G] (H : Subgroup G) (hs : RigidOver ⊥ H) (b : ℕ)
    (hb : ∀ p, H.index.factorization p ≤ b) :
    ∃ g : Fin (b+1) → G, Relative ⊥ ⊤ g := by
  classical
  generalize hcard : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    cases subsingleton_or_nontrivial G with
    | inl h =>
      exact ⟨fun _ => 1, fun _ => trivial, fun U _ _ x _ =>
        (Subsingleton.elim (1 : G) x) ▸ U.one_mem⟩
    | inr ht =>
      obtain ⟨N,p,hne,hN,hc,hp,hn,hmin⟩ := minimal_piece (G := G)
      let q := QuotientGroup.mk' N
      have hlt : Nat.card (G ⧸ N) < n := (quotient_smaller N hne).trans_eq hcard
      have hq : RigidOver ⊥ (H.map q) := by
        simpa only [Subgroup.map_bot] using rigid_image ⊥ H N hs
      have hb' : ∀ p, (H.map q).index.factorization p ≤ b := by
        have hd := (Nat.factorization_le_iff_dvd (H ⊔ N).index_ne_zero H.index_ne_zero).mpr
          (Subgroup.index_dvd_of_le le_sup_left)
        rw [quotient_index]
        exact fun p => (hd p).trans (hb p)
      obtain ⟨x,hx⟩ := ih _ hlt (H.map q) hq hb' rfl
      have hx' : Relative ((⊥ : Subgroup G).map q) ⊤ x := by rwa [Subgroup.map_bot]
      obtain ⟨f,hf⟩ := lift_quotient ⊥ N hx'
      by_cases hNH : N ≤ H
      · refine ⟨f,hf.1,?_⟩
        intro U _ hu
        have hprod : U ⊔ N = ⊤ := top_unique
          (hf.2 _ (sup_le bot_le le_sup_right) (fun i => (show U ≤ U ⊔ N from le_sup_left) (hu i)))
        apply le_of_eq
        symm
        apply hs U bot_le
        intro g
        have hmem : g ∈ (↑(U ⊔ N) : Set G) := by rw [hprod]; exact mem_top _
        rw [mul_normal] at hmem
        obtain ⟨u,hu',a,ha,rfl⟩ := hmem
        exact ⟨a,hNH ha,by simpa using hu'⟩
      have hdrop := (exponent_drop H N hp hn hNH).trans_le (hb p)
      have hbound := rigid_complement_count N (H ⊔ N) hp hn hmin le_sup_right (rigid_enlarge H N hs)
      apply lift_relative N ⊥ hmin f hf
      have hle : Nat.card {M : Subgroup G // ⊥ ≤ M ∧ N.IsComplement' M} ≤
          Nat.card {M : Subgroup G // N.IsComplement' M} := by
        exact Nat.card_le_card_of_injective (fun M => ⟨M.val,M.property.2⟩)
          (fun _ _ h => Subtype.ext (congrArg (fun M : {M : Subgroup G // N.IsComplement' M} => M.val) h))
      exact (hle.trans hbound).trans_lt
        (Nat.pow_lt_pow_right ((N.one_lt_card_iff_ne_bot).mpr hne) (by omega))

/-- Tracey's bound in padded tuple form for solvable minimally transitive groups. -/
theorem tracey_solvable (X : Type) [Finite X] [Nonempty X] (M : Subgroup (Equiv.Perm X))
    [Group.IsSolvable M] (hm : Minimal TransitiveOn M) (b : ℕ)
    (hb : ∀ p : ℕ, (Nat.card X).factorization p ≤ b) :
    ∃ g : Fin (b+1) → Equiv.Perm X, closure (Set.range g) = M :=
  at_stabilizer M hm b hb (fun H hs => rigid_generators H hs b)

end Overgroups
