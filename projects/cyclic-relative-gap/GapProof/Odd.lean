module

public import GapProof.Base
public import GapProof.OddPower

@[expose] public section

/-!
# The number of cyclic subgroups modulo an odd prime

For a noncyclic p-group K, count incidences between cyclic subgroups and
homomorphisms to the group of order p. Every cyclic subgroup contributes
zero modulo p. The rows with noncyclic kernels are handled by induction.
When there are cyclic kernels of order at least p², the remaining rows
are constant off the annihilator of the unique noncyclic maximal subgroup.

The character-counting lemmas adapt the incidence argument in
MidasLab's RelProof.Card, now restricted to cyclic subgroups.
-/

namespace Gap
namespace OddAux

open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Group K] [Finite K]

private abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

omit hp in
private theorem cp_card : Nat.card (Cp p) = p := Nat.card_zmod _

private theorem exists_character (hg : IsPGroup p K) (H : Subgroup K) (h : H ≠ ⊤) :
    ∃ f : K →* Cp p, H ≤ f.ker ∧ f ≠ 1 := by
  have : Group.IsNilpotent K := hg.isNilpotent
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left h
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hm : Nat.card (K ⧸ M) = p := M.index_eq_card.symm.trans (hg.isCoatom_iff_index_eq_prime.mp hM)
  let e : (K ⧸ M) ≃* Cp p := mulEquivOfPrimeCardEq hm cp_card
  let f := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hk : f.ker = M := by
    ext x
    change e (QuotientGroup.mk' M x) = 1 ↔ x ∈ M
    rw [map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff x
  exact ⟨f, hk.symm ▸ hHM, fun hf => hM.1 (hk.symm.trans (MonoidHom.ker_eq_top_iff.mpr hf))⟩

omit [Finite K] in
private theorem kernel_card {n : ℕ} (hk : Nat.card K = p^(n+1)) (f : K →* Cp p)
    (hf : f ≠ 1) : Nat.card f.ker = p^n := by
  have d : Nat.card f.range ∣ p := dvd_trans f.range.card_subgroup_dvd_card cp_card.dvd
  have he : f.ker.index = p := by
    rw [Subgroup.index_ker]
    exact (hp.out.eq_one_or_self_of_dvd _ d).resolve_left
      ((f.range.one_lt_card_iff_ne_bot.mpr (mt MonoidHom.range_eq_bot_iff.mp hf)).ne')
  apply Nat.eq_of_mul_eq_mul_right hp.out.pos
  rw [← pow_succ, ← hk]
  simpa only [he] using f.ker.card_mul_index

private def annihilator (p : ℕ) (H : Subgroup K) : Subgroup (K →* Cp p) where
  carrier := { f | H ≤ f.ker }
  one_mem' := fun {_} _ => rfl
  mul_mem' := by
    intro f g hf hg x hx
    change f x * g x = 1
    rw [MonoidHom.mem_ker.mp (hf hx), MonoidHom.mem_ker.mp (hg hx), one_mul]
  inv_mem' := by
    intro f hf x hx
    change (f x)⁻¹ = 1
    rw [MonoidHom.mem_ker.mp (hf hx), inv_one]

private local instance finite_hom : Finite (K →* Cp p) :=
  Finite.of_injective (fun f : K →* Cp p => (⇑f : K → Cp p))
    (fun _ _ h => DFunLike.coe_injective h)

private theorem annihilator_card (hg : IsPGroup p K) (H : Subgroup K) (h : H ≠ ⊤) :
    p ∣ Nat.card (annihilator p H) := by
  have ha : IsPGroup p (K →* Cp p) := by
    intro f
    refine ⟨1, ?_⟩
    ext x
    rw [pow_one, MonoidHom.pow_apply]
    have hpow : f x ^ Nat.card (Cp p) = 1 := pow_card_eq_one'
    rw [cp_card] at hpow
    exact hpow
  obtain ⟨f, hf, hn⟩ := exists_character hg H h
  have ht : Nontrivial (annihilator p H) :=
    ⟨⟨⟨f,hf⟩, 1, fun eq => hn (congrArg Subtype.val eq)⟩⟩
  obtain ⟨n, hn, he⟩ := (ha.to_subgroup _).nontrivial_iff_card.mp ht
  exact he.symm ▸ dvd_pow_self p hn.ne'

private theorem incidence_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ x : α, if P x then (1 : ZMod p) else 0) = Nat.card {x // P x} := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem hom_count (hg : IsPGroup p K) (hk : 1 < Nat.card K) :
    p ∣ Nat.card (K →* Cp p) := by
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hk
  have hh : p ∣ Nat.card (annihilator p (⊥ : Subgroup K)) := annihilator_card hg _ bot_ne_top
  exact dvd_trans hh (Subgroup.card_subgroup_dvd_card _)

private abbrev Cycs (G : Type) [Group G] := {H : Subgroup G // IsCyclic H}

private noncomputable def gap (p : ℕ) (G : Type) [Group G] : ZMod p :=
  (Nat.card (Cycs G) : ZMod p) - 2

omit [Finite K] hp in
private theorem gap_equiv {L : Type} [Group L] (e : K ≃* L) : gap p K = gap p L := by
  have eq : Cycs K ≃ Cycs L :=
    Equiv.subtypeEquiv e.mapSubgroup.toEquiv (fun H => (e.subgroupMap H).isCyclic)
  unfold gap
  rw [Nat.card_congr eq]

private theorem gap_prime (h : Nat.card K = p) : gap p K = 0 := by
  have : Fact (Nat.card K).Prime := ⟨h.symm ▸ hp.out⟩
  have : IsCyclic K := isCyclic_of_prime_card h
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (h.symm ▸ hp.out.one_lt)
  have hc : Nat.card (Cycs K) = 2 := by
    refine Nat.card_eq_two_iff.mpr
      ⟨⟨⊥,inferInstance⟩,⟨⊤,inferInstance⟩,fun eq => bot_ne_top (congrArg Subtype.val eq),?_⟩
    ext H
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact H.val.eq_bot_or_eq_top_of_prime_card.imp Subtype.ext Subtype.ext
  simp [gap,hc]

omit [Finite K] in
private theorem cyc_kernel (f : K →* Cp p) :
    Nat.card (Cycs f.ker) = Nat.card {X : Cycs K // X.val ≤ f.ker} := by
  apply Nat.card_congr
  let e := Subgroup.MapSubtype.orderIso f.ker
  let a : Cycs f.ker ≃ {Y : {H : Subgroup K // H ≤ f.ker} // IsCyclic Y.val} :=
    Equiv.subtypeEquiv e.toEquiv fun H =>
      (H.equivMapOfInjective f.ker.subtype f.ker.subtype_injective).isCyclic
  exact a.trans {
    toFun := fun Y => ⟨⟨Y.val.val, Y.property⟩, Y.val.property⟩
    invFun := fun X => ⟨⟨X.val.val, X.property⟩, X.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private noncomputable local instance fintype_hom : Fintype (K →* Cp p) := Fintype.ofFinite _

private theorem incidence (hg : IsPGroup p K) (hn : ¬ IsCyclic K)
    (hs : 1 < Nat.card K) : (∑ f : K →* Cp p, gap p f.ker) = 0 := by
  let := Fintype.ofFinite (Cycs K)
  have hc : (Nat.card (K →* Cp p) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (hom_count hg hs)
  have h (f : K →* Cp p) : (Nat.card (Cycs f.ker) : ZMod p) =
      ∑ X : Cycs K, if X.val ≤ f.ker then 1 else 0 := by
    rw [incidence_sum (fun X : Cycs K => X.val ≤ f.ker), cyc_kernel]
  unfold gap
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hc, zero_mul, sub_zero]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro X _
  have ne : X.val ≠ ⊤ := fun eq => hn (Subgroup.topEquiv.isCyclic.mp (eq ▸ X.property))
  rw [incidence_sum (fun f : K →* Cp p => X.val ≤ f.ker)]
  exact (ZMod.natCast_eq_zero_iff ..).mpr (annihilator_card hg _ ne)

private theorem exception_sum {m : ℕ} (ho : p ≠ 2) (hk : Nat.card K = p^(m+3))
    (hn : ¬ IsCyclic K) (ih : ∀ f : K →* Cp p, f ≠ 1 → ¬ IsCyclic f.ker → gap p f.ker = 0)
    (g : K →* Cp p) (hgne : g ≠ 1) (hgc : IsCyclic g.ker) :
    (∑ f : K →* Cp p, if f = 1 then 0 else gap p f.ker) = 0 := by
  have hg := IsPGroup.of_card hk
  have hc := kernel_card hk g hgne
  have hi : g.ker.index = p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := g.ker))
    rw [Subgroup.card_mul_index,hc,← pow_succ,hk]
  obtain ⟨S,hst,hS⟩ := exceptional ho hk hn g.ker hgc hi hc
  have hom0 : (Nat.card (K →* Cp p) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (hom_count hg (by
      rw [hk]; exact one_lt_pow₀ hp.out.one_lt (by omega)))
  have ann0 : (Nat.card {f : K →* Cp p // S ≤ f.ker} : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (annihilator_card hg S hst)
  have row (f : K →* Cp p) :
      (if f = 1 then 0 else gap p f.ker) =
      (1 - (if S ≤ f.ker then 1 else 0)) * gap p g.ker := by
    by_cases hf : f = 1
    · rw [ite_eq_left hf, ite_eq_left (show S ≤ f.ker by
        rw [MonoidHom.ker_eq_top_iff.mpr hf]; exact le_top),sub_self,zero_mul]
    rw [ite_eq_right hf]
    have hfk := kernel_card hk f hf
    by_cases hcy : IsCyclic f.ker
    · rw [ite_eq_right (fun h => (hS f.ker hfk).mpr h hcy),sub_zero,one_mul]
      exact gap_equiv (mulEquivOfCyclicCardEq (hfk.trans hc.symm))
    · rw [ite_eq_left ((hS f.ker hfk).mp hcy),sub_self,zero_mul,ih f hf hcy]
  simp_rw [row]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, incidence_sum (fun f : K →* Cp p => S ≤ f.ker),
    ann0, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    hom0,zero_mul,sub_zero,zero_mul]

private theorem vanishing (ho : p ≠ 2) {n : ℕ} (hk : Nat.card K = p^n)
    (hn : ¬ IsCyclic K) : gap p K = 0 := by
  induction n generalizing K with
  | zero =>
    rw [pow_zero] at hk
    have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hk).1
    exact (hn inferInstance).elim
  | succ n ih =>
    have hs : 1 < Nat.card K := by
      rw [hk]
      exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)
    have all := incidence (IsPGroup.of_card hk) hn hs
    have other : ∀ f : K →* Cp p, f ≠ 1 → ¬ IsCyclic f.ker → gap p f.ker = 0 :=
      fun f hf hc => ih (kernel_card hk f hf) hc
    have nz : (∑ f : K →* Cp p, if f = 1 then 0 else gap p f.ker) = 0 := by
      by_cases h : ∃ g : K →* Cp p, g ≠ 1 ∧ IsCyclic g.ker
      · obtain ⟨g,hg,hc⟩ := h
        match n with
        | 0 => exact (hn (isCyclic_of_prime_card (by simpa using hk : Nat.card K = p))).elim
        | 1 =>
          apply Finset.sum_eq_zero
          intro f _
          split
          · rfl
          · next hf => exact gap_prime (by simpa using kernel_card hk f hf)
        | m+2 => exact exception_sum ho hk hn other g hg hc
      apply Finset.sum_eq_zero
      intro f _
      split
      · rfl
      · next hf => exact other f hf (fun hc => h ⟨f,hf,hc⟩)
    have row (f : K →* Cp p) : gap p f.ker = (if f = 1 then gap p K else 0) +
        (if f = 1 then 0 else gap p f.ker) := by
      by_cases hf : f = 1
      · rw [ite_eq_left hf, ite_eq_left hf, add_zero,MonoidHom.ker_eq_top_iff.mpr hf]
        exact gap_equiv Subgroup.topEquiv
      · rw [ite_eq_right hf,ite_eq_right hf,zero_add]
    rw [Finset.sum_congr rfl (fun f _ => row f)] at all
    rw [Finset.sum_add_distrib, nz, add_zero, Finset.sum_ite_eq',ite_eq_left
      (Finset.mem_univ _)] at all
    exact all

end OddAux

/-- A noncyclic finite p-group at an odd prime has 2 modulo p cyclic subgroups,
including the trivial subgroup. -/
theorem odd_card {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (K : Type) [Group K] [Finite K]
    (hg : IsPGroup p K) (hn : ¬ IsCyclic K) :
    Nat.card {H : Subgroup K // IsCyclic H} ≡ 2 [MOD p] := by
  obtain ⟨n,hn'⟩ := IsPGroup.iff_card.mp hg
  have h := OddAux.vanishing hp hn' hn
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_ofNat]
  exact sub_eq_zero.mp h

end Gap
