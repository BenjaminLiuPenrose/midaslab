module

public import Overgroups.Prime
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Sylow choices for an interval of subgroups

For a fixed prime p, each K containing H has a Sylow p-subgroup in one of
at most [G : H] / p^e intervals, where e = v_p([G : H]). First choose Sylow subgroups along H ≤ K ≤ G.
Then conjugate the whole chain of Sylow subgroups by a single element of H.
The orbit count below proves the estimate of Guerra–Mastrogiacomo–Spiga,
Lemma 3.1 by orbit-stabilizer on the coset space.
-/

namespace Overgroups

open scoped Pointwise

variable {G : Type} [Group G] [Finite G] {p : ℕ}

/-- Restrict a Sylow subgroup successively along a chain. -/
private theorem adapted_sylow [Fact p.Prime] {H K : Subgroup G} (h : H ≤ K) :
    ∃ P : Sylow p G, ¬ p ∣ (P : Subgroup G).relIndex H ∧ ¬ p ∣ (P : Subgroup G).relIndex K := by
  let T : Sylow p H := Classical.arbitrary _
  obtain ⟨R, hR⟩ := T.exists_comap_eq_of_injective (Subgroup.inclusion_injective h)
  obtain ⟨P, hP⟩ := R.exists_comap_subtype_eq
  refine ⟨P, ?_, ?_⟩
  · change ¬ p ∣ (((P : Subgroup G).comap K.subtype).comap (Subgroup.inclusion h)).index
    rw [hP, hR]
    exact T.not_dvd_index
  · change ¬ p ∣ ((P : Subgroup G).comap K.subtype).index
    rw [hP]
    exact R.not_dvd_index

/-- An adapted Sylow subgroup sees the whole p-part of the index. -/
theorem sylow_intersection_index [hp : Fact p.Prime] (P : Sylow p G) (H : Subgroup G)
    (h : ¬ p ∣ (P : Subgroup G).relIndex H) :
    (H ⊓ (P : Subgroup G)).relIndex P = p ^ H.index.factorization p := by
  have hd := H.relIndex_dvd_card P
  rw [P.card_eq_multiplicity] at hd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  have ht : H.relIndex P * (P : Subgroup G).index =
      (P : Subgroup G).relIndex H * H.index := by
    rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right,
      ← Subgroup.inf_relIndex_left, Subgroup.relIndex_mul_index inf_le_left]
  have hf := congrArg (fun m : ℕ => m.factorization p) ht
  have h1 : H.relIndex P ≠ 0 := Subgroup.index_ne_zero (H := H.subgroupOf P)
  have h2 : (P : Subgroup G).relIndex H ≠ 0 :=
    Subgroup.index_ne_zero (H := (P : Subgroup G).subgroupOf H)
  rw [Nat.factorization_mul h1 Subgroup.index_ne_zero,
    Nat.factorization_mul h2 Subgroup.index_ne_zero,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd P.not_dvd_index,
    Nat.factorization_eq_zero_of_not_dvd h, hk, Nat.factorization_pow_self hp.out,
    add_zero, zero_add] at hf
  rw [Subgroup.inf_relIndex_right, hk, hf]

omit [Finite G] in
/-- Conjugation by an element of H preserves the index of the intersection in H. -/
private theorem sylow_conj_index (P : Sylow p G) {g : G} {H : Subgroup G} (hg : g ∈ H) :
    ((g • P : Sylow p G) : Subgroup G).relIndex H = (P : Subgroup G).relIndex H := by
  have h := Subgroup.relIndex_pointwise_smul (MulAut.conj g) (P : Subgroup G) H
  rw [Subgroup.conj_smul_eq_self_of_mem hg] at h
  exact h

open MulAction

/-- Fix a Sylow subgroup A and let it act on the coset space G/H. -/
private abbrev SylowOrbits (A : Sylow p G) (H : Subgroup G) :=
  orbitRel.Quotient (A : Subgroup G) (G ⧸ H)

private noncomputable def orbitSylow (A : Sylow p G) (H : Subgroup G)
    (i : SylowOrbits A H) : Sylow p G :=
  (Quotient.out (Quotient.out i))⁻¹ • A

/-- Taking one coset per orbit still gives representatives up to H-conjugacy. -/
private theorem sylow_cosets [Fact p.Prime] (H : Subgroup G) (A P : Sylow p G) :
    ∃ i : SylowOrbits A H, ∃ g ∈ H, orbitSylow A H i = g • P := by
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G A P
  let i : SylowOrbits A H := Quotient.mk _ (↑x⁻¹ : G ⧸ H)
  have hi : Quotient.out i ∈ orbit (A : Subgroup G) (↑x⁻¹ : G ⧸ H) :=
    Quotient.exact (Quotient.out_eq i)
  obtain ⟨a, ha⟩ := mem_orbit_iff.mp hi
  change (↑((a : G) * x⁻¹) : G ⧸ H) = Quotient.out i at ha
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H ((a : G) * x⁻¹)
  rw [ha] at hh
  have hA : (a : G)⁻¹ • A = A :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer
      ((A : Subgroup G).inv_mem a.property))
  refine ⟨i, (h : G)⁻¹, H.inv_mem h.property, ?_⟩
  rw [orbitSylow, hh, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul, hA, hx]

omit [Finite G] in
/-- For a coset gH, the stabilizer in A is the intersection with gHg⁻¹.
Conjugating by g⁻¹ expresses its index in terms of the chosen Sylow subgroup. -/
private theorem sylow_orbit_size (H : Subgroup G) (A : Sylow p G)
    (i : SylowOrbits A H) :
    Nat.card (orbit (A : Subgroup G) (Quotient.out i)) = H.relIndex (orbitSylow A H i) := by
  let g : G := Quotient.out (Quotient.out i)
  have hg : Quotient.out i = g • (↑(1 : G) : G ⧸ H) := by
    change Quotient.out i = (↑(g * 1) : G ⧸ H)
    rw [mul_one]
    exact (QuotientGroup.out_eq' _).symm
  have hstab : stabilizer G (Quotient.out i) = MulAut.conj g • H := by
    rw [hg, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
    rfl
  rw [Nat.card_coe_set_eq, ← index_stabilizer, ← stabilizer_subgroupOf, hstab]
  change (MulAut.conj g • H).relIndex (A : Subgroup G) =
    H.relIndex ((g⁻¹ • A : Sylow p G) : Subgroup G)
  rw [← Subgroup.relIndex_pointwise_smul (MulAut.conj g) H
    ((g⁻¹ • A : Sylow p G) : Subgroup G)]
  change _ = (MulAut.conj g • H).relIndex ((g • g⁻¹ • A : Sylow p G) : Subgroup G)
  rw [smul_inv_smul]

/-- Orbits of size k have at most |X|/k representatives. -/
private theorem orbit_count {U X : Type} [Group U] [MulAction U X] [Finite X]
    (s : Finset (orbitRel.Quotient U X)) {k : ℕ} (hk : 0 < k)
    (h : ∀ i ∈ s, Nat.card (orbit U (Quotient.out i)) = k) :
    Nat.card s ≤ Nat.card X / k := by
  let := Fintype.ofFinite (orbitRel.Quotient U X)
  rw [Nat.le_div_iff_mul_le hk, Nat.card_congr (selfEquivSigmaOrbits U X), Nat.card_sigma]
  have hs := Finset.sum_le_sum_of_subset (f := fun i => Nat.card (orbit U (Quotient.out i)))
    (Finset.subset_univ s)
  refine le_trans ?_ hs
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Bound a union by the size of the index set times its largest member. -/
private theorem union_fourth {ι α : Type} [Finite ι] [Finite α]
    (D : ι → Set α) {B : ℕ} (h : ∀ i, Nat.card (D i) ^ 4 ≤ B) :
    Nat.card (⋃ i, D i : Set α) ^ 4 ≤ Nat.card ι ^ 4 * B := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr hne =>
    let := Fintype.ofFinite ι
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (D i).ncard)
      Finset.univ_nonempty
    have hu : Nat.card (⋃ i, D i : Set α) ≤ Nat.card ι * Nat.card (D i) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      refine (Set.ncard_iUnion_le_of_fintype D).trans ?_
      simpa only [Finset.card_univ, smul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ _ _ hi
    refine (Nat.pow_le_pow_left hu 4).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (h i)

/-- A bounded family containing a Sylow p-subgroup of each overgroup of H.
The number of intervals used is at most the prime-to-p part of the index. -/
theorem sylow_options (H : Subgroup G) (p : ℕ) (hp : p.Prime) :
    ∃ D : Set (Subgroup G), Nat.card D ^ 4 ≤
      (H.index / p ^ H.index.factorization p) ^ 4 *
      (p ^ H.index.factorization p) ^ (H.index.factorization p + 4) ∧
      ∀ K : Subgroup G, H ≤ K → ∃ Q ∈ D, Q ≤ K ∧ ¬ p ∣ Q.relIndex K := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A : Sylow p G := Classical.arbitrary _
  let := Fintype.ofFinite (SylowOrbits A H)
  let P := orbitSylow A H
  let s : Finset (SylowOrbits A H) :=
    Finset.univ.filter fun i => ¬ p ∣ (P i : Subgroup G).relIndex H
  have good (i : SylowOrbits A H) (hi : i ∈ s) :
      (H ⊓ (P i : Subgroup G)).relIndex (P i) = p ^ H.index.factorization p :=
    sylow_intersection_index (P i) H (Finset.mem_filter.mp hi).2
  have hs : Nat.card s ≤ H.index / p ^ H.index.factorization p := by
    change Nat.card s ≤ Nat.card (G ⧸ H) / p ^ H.index.factorization p
    apply orbit_count s (pow_pos hp.pos _)
    intro i hi
    rw [sylow_orbit_size, ← Subgroup.inf_relIndex_right]
    exact good i hi
  let D : s → Set (Subgroup G) := fun i =>
    Set.Icc (H ⊓ (P i.val : Subgroup G)) (P i.val)
  refine ⟨⋃ i, D i, ?_, ?_⟩
  · refine le_trans (union_fourth D ?_) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 4))
    intro i
    exact prime_bound _ _ inf_le_right hp (good i.val i.property)
  · intro K hHK
    obtain ⟨R, hH, hK⟩ := adapted_sylow (p := p) hHK
    obtain ⟨i, g, hg, he⟩ := sylow_cosets H A R
    have hi : i ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      change ¬ p ∣ (orbitSylow A H i : Subgroup G).relIndex H
      rw [he, sylow_conj_index R hg]
      exact hH
    refine ⟨K ⊓ (P i : Subgroup G), Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩, inf_le_left, ?_⟩
    · exact ⟨inf_le_inf_right _ hHK, inf_le_right⟩
    · rw [Subgroup.inf_relIndex_left]
      change ¬ p ∣ (orbitSylow A H i : Subgroup G).relIndex K
      rw [he, sylow_conj_index R (hHK hg)]
      exact hK

/-- The saving in the orbit count absorbs the entire linear term
of the prime-power estimate. -/
theorem sylow_capped (H : Subgroup G) (p : ℕ) (hp : p.Prime) :
    ∃ D : Set (Subgroup G), Nat.card D ^ 4 ≤
      H.index ^ 4 * (p ^ H.index.factorization p) ^ H.index.factorization p ∧
      ∀ K : Subgroup G, H ≤ K → ∃ Q ∈ D, Q ≤ K ∧ ¬ p ∣ Q.relIndex K := by
  obtain ⟨D,hD,hK⟩ := sylow_options H p hp
  refine ⟨D,hD.trans ?_,hK⟩
  rw [Nat.add_comm (H.index.factorization p) 4, pow_add, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)

end Overgroups
