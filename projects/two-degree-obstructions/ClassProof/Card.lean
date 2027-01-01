module

public import Mathlib

@[expose] public section

/-!
# Subgroups of a finite p-group, modulo p

Count pairs of a subgroup and a homomorphism to a cyclic group of order p
which kills that subgroup. Every proper subgroup lies in a maximal subgroup,
and hence in the kernel of a nontrivial such homomorphism.
-/

namespace Rel

namespace Incidence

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

private theorem step {n : ℕ} (h : Nat.card K = p^(n+1))
    (ih : ∀ (L : Type) [Group L] [Finite L], Nat.card L = p^n →
      Nat.card (Subgroup L) ≡ n+1 [MOD p]) :
    Nat.card (Subgroup K) ≡ n+1+1 [MOD p] := by
  classical
  let := Fintype.ofFinite (K →* Cp p)
  let := Fintype.ofFinite (Subgroup K)
  have hg := IsPGroup.of_card h
  have hg' : 1 < Nat.card K := by
    rw [h]
    exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)
  have hs : (Nat.card (K →* Cp p) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hom_count hg hg')
  let i (f : K →* Cp p) (H : Subgroup K) : ZMod p := if H ≤ f.ker then 1 else 0
  have rows (f : K →* Cp p) : (∑ H, i f H) =
      ((n+1 : ℕ) : ZMod p) +
      if f = 1 then (Nat.card (Subgroup K) : ZMod p) - ((n+1 : ℕ) : ZMod p) else 0 := by
    unfold i
    rw [incidence_sum (fun H : Subgroup K => H ≤ f.ker)]
    split
    · next hf =>
        rw [MonoidHom.ker_eq_top_iff.mpr hf]
        simp only [le_top, Nat.card_subtype_true]
        ring
    · next hf =>
        rw [add_zero, ← Nat.card_congr (Subgroup.MapSubtype.orderIso f.ker).toEquiv]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ih f.ker (kernel_card h f hf))
  have cols (H : Subgroup K) : (∑ f, i f H) = if H = ⊤ then 1 else 0 := by
    by_cases he : H = ⊤
    · subst H
      simp [i, MonoidHom.ker_eq_top_iff]
    · unfold i
      rw [incidence_sum (fun f : K →* Cp p => H ≤ f.ker), ite_eq_right he]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (annihilator_card hg H he)
  have count : (∑ f, ∑ H, i f H) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [cols]
    simp
  simp_rw [rows] at count
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, hs, zero_mul, zero_add,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at count
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_one, add_comm]
  exact (sub_eq_iff_eq_add.mp count)

end Incidence

/-- A finite group of order p^n has 1 + n subgroups modulo p. -/
theorem lattice_card {p n : ℕ} [Fact p.Prime] (K : Type) [Group K] [Finite K]
    (h : Nat.card K = p^n) : Nat.card (Subgroup K) ≡ n+1 [MOD p] := by
  induction n generalizing K with
  | zero =>
    rw [pow_zero] at h
    have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp h).1
    rw [Nat.card_unique]
  | succ n ih => exact Incidence.step h ih

end Rel
