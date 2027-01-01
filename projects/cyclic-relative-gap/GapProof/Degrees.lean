module

public import GapProof.Base

@[expose] public section

/-!
# Recovering the normalized weights from the two relative cyclic degrees

The probability uses ordered pairs and includes the trivial cyclic subgroup
on each side. The partner on the right ranges over the whole ambient group.
-/

namespace Gap

open Subgroup Finset
open scoped Pointwise Classical

/-- Relative cyclic subgroup commutativity degree, with the first subgroup
represented by its image in the ambient group. -/
noncomputable def csd {G : Type} [Group G] (H : Subgroup G) : ℚ :=
  (Nat.card {r : Subgroup G × Subgroup G // r.1 ≤ H ∧ IsCyclic r.1 ∧ IsCyclic r.2 ∧
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)} : ℚ) /
  ((Nat.card {X : Subgroup H // IsCyclic X} : ℚ) * Nat.card {Y : Subgroup G // IsCyclic Y})

namespace Degrees

variable {G : Type} [Group G]

/-- Number of cyclic partners in G that do not permute with X. -/
noncomputable def failures (X : Subgroup G) : ℕ :=
  Nat.card {Y : Subgroup G // IsCyclic Y ∧ ¬ Perm X Y}

theorem failures_zero {X : Subgroup G} (h : Good X) : failures X = 0 := by
  unfold failures
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun Y => Y.2.2 (h Y.1 Y.2.1)⟩

theorem failures_conj (g : G) (X : Subgroup G) :
    failures (X.map (MulAut.conj g).toMonoidHom) = failures X := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAut.conj g).mapSubgroup.toEquiv fun Y => ?_
  refine and_congr (Y.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).isCyclic ?_
  change _ ↔ (X.map (MulAut.conj g).toMonoidHom : Set G) *
    (Y.map (MulAut.conj g).toMonoidHom : Set G) ≠
    (Y.map (MulAut.conj g).toMonoidHom : Set G) * (X.map (MulAut.conj g).toMonoidHom : Set G)
  rw [Subgroup.coe_map, Subgroup.coe_map, ← Set.image_mul, ← Set.image_mul]
  exact not_congr (Set.image_injective.mpr (MulAut.conj g).injective).eq_iff.symm

theorem bot_good : Good (⊥ : Subgroup G) :=
  fun _ _ => (Subgroup.set_mul_normal_comm _ _).symm

variable [Fintype (Subgroup G)]

theorem card_cyc (H : Subgroup G) :
    (cyc H).card = Nat.card {X : Subgroup H // IsCyclic X} := by
  let e : {X : Subgroup H // IsCyclic X} ≃ {X : Subgroup G // X ≤ H ∧ IsCyclic X} :=
    { toFun := fun X => ⟨X.1.map H.subtype, map_subtype_le X.1,
        (X.1.equivMapOfInjective H.subtype H.subtype_injective).isCyclic.mp X.2⟩
      invFun := fun X => ⟨X.1.subgroupOf H, (subgroupOfEquivOfLe X.2.1).isCyclic.mpr X.2.2⟩
      left_inv := fun X => Subtype.ext (Subgroup.map_injective H.subtype_injective
        (map_subgroupOf_eq_of_le (map_subtype_le X.1)))
      right_inv := fun X => Subtype.ext (map_subgroupOf_eq_of_le X.2.1) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem cyc_pos (H : Subgroup G) : 0 < (cyc H).card :=
  card_pos.mpr ⟨⊥,mem_cyc.mpr ⟨bot_le,by infer_instance⟩⟩

theorem ambient_pos :
    0 < Nat.card {Y : Subgroup G // IsCyclic Y} := by
  let : Nonempty {Y : Subgroup G // IsCyclic Y} := ⟨⟨⊥,by infer_instance⟩⟩
  exact Nat.card_pos

theorem failures_pos {X : Subgroup G} (h : ¬ Good X) : 0 < failures X := by
  unfold Good at h
  push Not at h
  obtain ⟨Y,hy,hf⟩ := h
  let : Nonempty {Y : Subgroup G // IsCyclic Y ∧ ¬ Perm X Y} := ⟨⟨Y,hy,hf⟩⟩
  exact Nat.card_pos

theorem complement (H : Subgroup G) :
    (∑ X ∈ cyc H, (failures X : ℚ)) =
    (1 - csd H) * ((cyc H).card * (Nat.card {Y : Subgroup G // IsCyclic Y} : ℚ)) := by
  let ok (X : Subgroup G) := Nat.card {Y : Subgroup G // IsCyclic Y ∧ Perm X Y}
  have pair (X : Subgroup G) :
      (failures X : ℚ) + ok X = Nat.card {Y : Subgroup G // IsCyclic Y} := by
    have eq : failures X + ok X = Nat.card {Y : Subgroup G // IsCyclic Y} := by
      unfold failures ok
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [add_comm]
      simpa only [filter_filter] using
        (card_filter_add_card_filter_not (s:=univ.filter (fun Y : Subgroup G => IsCyclic Y)) (Perm X))
    exact_mod_cast eq
  have cnt : Nat.card {r : Subgroup G × Subgroup G // r.1 ≤ H ∧ IsCyclic r.1 ∧ IsCyclic r.2 ∧
      Perm r.1 r.2} = ∑ X ∈ cyc H, ok X := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (X Y : Subgroup G) => X ≤ H ∧ IsCyclic X ∧ IsCyclic Y ∧ Perm X Y)), Nat.card_sigma, cyc, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : X ≤ H ∧ IsCyclic X
    · simp only [h.1,h.2,true_and,ite_true,ok]
    · simp only [← and_assoc (a:=X ≤ H) (b:=IsCyclic X),h,false_and,ite_false]
      simp
  have total : (∑ X ∈ cyc H, (failures X : ℚ)) + (∑ X ∈ cyc H, (ok X : ℚ)) =
      (cyc H).card * (Nat.card {Y : Subgroup G // IsCyclic Y} : ℚ) := by
    rw [← sum_add_distrib]
    simp only [pair, sum_const, nsmul_eq_mul]
  have den : ((cyc H).card : ℚ) * Nat.card {Y : Subgroup G // IsCyclic Y} ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (cyc_pos H).ne')
      (Nat.cast_ne_zero.mpr ambient_pos.ne')
  unfold csd
  unfold Perm at cnt
  rw [← card_cyc H,sub_mul,one_mul,div_mul_cancel₀ _ den,cnt,Nat.cast_sum]
  exact eq_sub_of_add_eq total

/-- The probability is one if every cyclic subgroup of H permutes with
every cyclic subgroup of G. -/
theorem perfect {H : Subgroup G} (good : AllGood H) : csd H = 1 := by
  have sum : (∑ X ∈ cyc H, (failures X : ℚ)) = 0 := by
    apply sum_eq_zero
    intro X hx
    rw [failures_zero (good X (mem_cyc.mp hx).1 (mem_cyc.mp hx).2),Nat.cast_zero]
  have den : ((cyc H).card : ℚ) * Nat.card {Y : Subgroup G // IsCyclic Y} ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (cyc_pos H).ne') (Nat.cast_ne_zero.mpr ambient_pos.ne')
  rw [complement] at sum
  exact (sub_eq_zero.mp ((mul_eq_zero.mp sum).resolve_right den)).symm

theorem imperfect {H : Subgroup G} (bad : ¬ AllGood H) : csd H < 1 := by
  unfold AllGood at bad
  push Not at bad
  obtain ⟨X,xh,cx,bx⟩ := bad
  have sum : 0 < (∑ X ∈ cyc H, (failures X : ℚ)) :=
    sum_pos' (fun _ _ => Nat.cast_nonneg _)
      ⟨X,mem_cyc.mpr ⟨xh,cx⟩,Nat.cast_pos.mpr (failures_pos bx)⟩
  rw [complement] at sum
  exact sub_pos.mp (pos_of_mul_pos_left sum (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem two_values (h : (Set.range (csd (G:=G))).ncard = 2) :
    ∃ t : ℚ, t < 1 ∧ (∃ H : Subgroup G, ¬ AllGood H) ∧
      ∀ H : Subgroup G, ¬ AllGood H → csd H = t := by
  have one : (1 : ℚ) ∈ Set.range (csd (G:=G)) := by
    refine ⟨⊥,perfect ?_⟩
    intro X hx _
    rw [le_bot_iff.mp hx]
    exact bot_good
  obtain ⟨a,b,hab,hr⟩ := Set.ncard_eq_two.mp h
  rw [hr,Set.mem_insert_iff,Set.mem_singleton_iff] at one
  have all (H : Subgroup G) : csd H = a ∨ csd H = b := by
    have m : csd H ∈ Set.range (csd (G:=G)) := Set.mem_range_self _
    simpa only [hr,Set.mem_insert_iff,Set.mem_singleton_iff] using m
  have ex : ∃ t : ℚ, t ≠ 1 ∧ t ∈ Set.range (csd (G:=G)) ∧
      ∀ H : Subgroup G, csd H ≠ 1 → csd H = t := by
    rcases one with ha|hb
    · subst a
      exact ⟨b,hab.symm,by rw [hr]; simp,fun H hn => (all H).resolve_left hn⟩
    · subst b
      exact ⟨a,hab,by rw [hr]; simp,fun H hn => (all H).resolve_right hn⟩
  obtain ⟨t,ht,⟨H,rfl⟩,htwo⟩ := ex
  have bad : ¬ AllGood H := fun a => ht (perfect a)
  exact ⟨_,imperfect bad,⟨H,bad⟩,fun J hn => htwo J (imperfect hn).ne⟩

/-- The weights are the numbers of failures divided by a common positive mean. -/
noncomputable def normalized (t : ℚ) (X : Subgroup G) : ℚ :=
  failures X / ((1-t) * Nat.card {Y : Subgroup G // IsCyclic Y})

theorem scale_pos {t : ℚ} (ht : t < 1) :
    0 < (1-t) * (Nat.card {Y : Subgroup G // IsCyclic Y} : ℚ) :=
  mul_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr ambient_pos)

theorem normalized_total {t : ℚ} (ht : t < 1) (H : Subgroup G)
    (he : csd H = t) : D (normalized t) H = 0 := by
  simp only [D, normalized, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← sum_div, complement, he]
  apply sub_eq_zero.mpr
  symm
  apply (div_eq_iff (scale_pos (G:=G) ht).ne').mpr
  ring

variable [Finite G]

omit [Fintype (Subgroup G)] in
/-- Inside a cyclic p-group any two subgroups are comparable. -/
theorem chain {p : ℕ} [Fact p.Prime] {A X B : Subgroup G}
    (hp : IsPGroup p B) (hc : IsCyclic B) (a : A ≤ B) (x : X ≤ B) :
    A ≤ X ∨ X ≤ A := by
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp (hp.to_le a)
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (hp.to_le x)
  have sub {L R : Subgroup G} (l : L ≤ B) (r : R ≤ B) (hd : Nat.card L ∣ Nat.card R) :
      L ≤ R := by
    have d : Nat.card (L.subgroupOf B) ∣ Nat.card (R.subgroupOf B) := by
      rwa [Nat.card_congr (subgroupOfEquivOfLe l).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe r).toEquiv]
    exact fun z hz => (IsCyclic.subgroup_le_iff_card_dvd.mpr d)
      (show (⟨z,l hz⟩ : B) ∈ L.subgroupOf B from hz)
  rcases le_total m n with h|h
  · exact Or.inl (sub a x (by rw [hm,hn]; exact pow_dvd_pow p h))
  · exact Or.inr (sub x a (by rw [hm,hn]; exact pow_dvd_pow p h))

/-- A bad cyclic p-group would have weight strictly greater than one,
so it cannot lie properly inside another cyclic p-group. -/
theorem proper_good {w : Subgroup G → ℚ} (hb : w ⊥ = 0)
    (tot : ∀ H : Subgroup G, ¬ AllGood H → D w H = 0)
    (mono : ∀ {p : ℕ} [Fact p.Prime] {X Y : Subgroup G},
       IsPGroup p Y → IsCyclic Y → X ≤ Y → w X ≤ w Y)
    {p : ℕ} [Fact p.Prime] {A B : Subgroup G}
    (hp : IsPGroup p B) (cb : IsCyclic B) (lt : A < B) : Good A := by
  by_contra bad
  have ca : IsCyclic A := isCyclic_of_le lt.le
  have e := tot A (fun g => bad (g A le_rfl ca))
  have e' := tot B (fun g => bad (g A lt.le ca))
  have hi : 1 < w A := by
    by_contra! h
    have pos : 0 < D w A := by
      refine sum_pos' ?_ ⟨⊥,mem_cyc.mpr ⟨bot_le,by infer_instance⟩,by rw [hb]; norm_num⟩
      intro X hx
      exact sub_nonneg.mpr ((mono (hp.to_le lt.le) ca (mem_cyc.mp hx).1).trans h)
    exact pos.ne' e
  have subset : cyc A ⊆ cyc B :=
    fun X hx => mem_cyc.mpr ⟨(mem_cyc.mp hx).1.trans lt.le,(mem_cyc.mp hx).2⟩
  have neg : (∑ X ∈ cyc B \ cyc A, (1 - w X)) < 0 := by
    refine sum_neg (fun X hx => ?_) ⟨B, mem_sdiff.mpr ⟨mem_cyc.mpr ⟨le_rfl,cb⟩,
      fun h => lt.not_ge (mem_cyc.mp h).1⟩⟩
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    obtain ⟨x,cx⟩ := mem_cyc.mp hx
    have le := (chain hp cb lt.le x).resolve_right (fun t => hout (mem_cyc.mpr ⟨t,cx⟩))
    exact sub_neg.mpr (hi.trans_le (mono (hp.to_le x) cx le))
  have s := sum_sdiff (f:=fun X => 1 - w X) subset
  change _ + D w A = D w B at s
  rw [e,e',add_zero] at s
  exact neg.ne s

end Degrees

open Degrees

/-- Two relative cyclic probabilities would produce the weight identities and a
nonpermuting cyclic pair. The sole additional input is descent of permutability
along the subgroup chain of a cyclic group of prime-power order. -/
theorem rules_of_two {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    (down : ∀ {p : ℕ} [Fact p.Prime] {A B C : Subgroup G},
      IsPGroup p A → IsCyclic A → IsCyclic B → Perm A B → C ≤ A → Perm C B)
    (h : (Set.range (csd (G:=G))).ncard = 2) :
    ∃ w : Subgroup G → ℚ, Rules w ∧
      ∃ X Y : Subgroup G, IsCyclic X ∧ IsCyclic Y ∧ ¬ Perm X Y := by
  obtain ⟨t,ht,⟨H,hH⟩,htwo⟩ := two_values h
  let w := normalized (G:=G) t
  have pos := scale_pos (G:=G) ht
  have zero (X : Subgroup G) (hx : Good X) : w X = 0 := by
    simp only [w, normalized, failures_zero hx, Nat.cast_zero, zero_div]
  have tot (K : Subgroup G) (hk : ¬ AllGood K) : D w K = 0 :=
    normalized_total ht K (htwo K hk)
  have mono {p : ℕ} [Fact p.Prime] {X Y : Subgroup G}
      (hp : IsPGroup p Y) (cy : IsCyclic Y) (le : X ≤ Y) : w X ≤ w Y := by
    have e : failures X ≤ failures Y := by
      unfold failures
      refine Nat.card_le_card_of_injective (fun Z => ⟨Z.1,Z.2.1,?_⟩) ?_
      · exact fun h' => Z.2.2 (down hp cy Z.2.1 h' le)
      · exact fun _ _ he => Subtype.ext (congrArg (fun T : {Z : Subgroup G // IsCyclic Z ∧ ¬ Perm Y Z} => T.val) he)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr e) pos.le
  have proper {p : ℕ} [Fact p.Prime] {A B : Subgroup G} (hp : IsPGroup p B) (hb : IsCyclic B) (lt : A < B) : Good A :=
    proper_good (zero ⊥ bot_good) tot @mono hp hb lt
  refine ⟨w, ⟨fun X _ => zero X, ?_, tot, ?_, @proper, ?_⟩, ?_⟩
  · exact fun X _ hx => div_pos (Nat.cast_pos.mpr (failures_pos hx)) pos
  · intro g X
    simp only [w, normalized, failures_conj]
  · intro p hp A ha ca bad
    have total := tot A (fun good => bad (good A le_rfl ca))
    have s : ∑ X ∈ cyc A, w X = w A := by
      refine sum_eq_single A ?_ (fun hn => False.elim (hn (mem_cyc.mpr ⟨le_rfl,ca⟩)))
      exact fun X hx ne => zero X (proper ha ca (lt_of_le_of_ne (mem_cyc.mp hx).1 ne))
    rw [D,sum_sub_distrib,s,sum_const,nsmul_eq_mul,mul_one,sub_eq_zero] at total
    exact total.symm
  · unfold AllGood Good at hH
    push Not at hH
    obtain ⟨X,_,cx,Y,cy,f⟩ := hH
    exact ⟨X,Y,cx,cy,f⟩

end Gap
