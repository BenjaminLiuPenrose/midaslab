module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Subgroup intervals of prime-power index

A deliberately coarse form of the prime-power estimate. We count pairs of an
intermediate subgroup and an element of it outside the lower endpoint. Neither
endpoint is required to be normal, and the upper endpoint need not be a p-group.
-/

namespace Overgroups

noncomputable section

variable {G : Type} [Group G] [Finite G]

private def elements (K : Subgroup G) : Finset G :=
  (Set.toFinite (K : Set G)).toFinset

private theorem mem_elements {K : Subgroup G} {x : G} : x ∈ elements K ↔ x ∈ K :=
  Set.Finite.mem_toFinset _

private theorem card_elements (K : Subgroup G) : (elements K).card = Nat.card K := by
  change (elements K).card = Nat.card (K : Set G)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card]
  rfl

local instance : Finite (Subgroup G) :=
  Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

private def layer (S P : Subgroup G) (k : ℕ) : Finset (Subgroup G) :=
  (Set.toFinite {K : Subgroup G | S ≤ K ∧ K ≤ P ∧ K.relIndex P = k}).toFinset

private theorem mem_layer {S P K : Subgroup G} {k : ℕ} :
    K ∈ layer S P k ↔ S ≤ K ∧ K ≤ P ∧ K.relIndex P = k :=
  Set.Finite.mem_toFinset _

omit [Finite G] in
private theorem index_card {A B : Subgroup G} (h : A ≤ B) :
    A.relIndex B * Nat.card A = Nat.card B := by
  simpa only [inf_of_le_left h] using A.relIndex_mul_card B

private theorem layer_top {S P : Subgroup G} {k : ℕ} (hk : 0 < k)
    (htop : S.relIndex P ≤ k) : (layer S P k).card ≤ 1 := by
  have heq : ∀ K ∈ layer S P k, K = S := by
    intro K hK
    obtain ⟨hSK, hKP, hi⟩ := mem_layer.mp hK
    have hprod := S.relIndex_mul_relIndex K P hSK hKP
    rw [hi] at hprod
    have hle : S.relIndex K ≤ 1 :=
      Nat.le_of_mul_le_mul_right (by rw [hprod, one_mul]; exact htop) hk
    have hpos : 0 < S.relIndex K := Subgroup.index_pos (H := S.subgroupOf K)
    exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) hSK
  exact Finset.card_le_one.mpr fun K hK L hL => (heq K hK).trans (heq L hL).symm

/-- At least half of each strictly larger subgroup lies outside S. -/
private theorem layer_degree {S P K : Subgroup G} {k : ℕ}
    (hl : k < S.relIndex P) (hK : K ∈ layer S P k)
    [DecidableEq G] [∀ (U : Subgroup G) (x : G), Decidable (x ∈ U)] :
    Nat.card P ≤ (2 * k) *
      ((elements P \ elements S).bipartiteAbove (fun U : Subgroup G => fun x => x ∈ U) K).card := by
  obtain ⟨hSK, hKP, hi⟩ := mem_layer.mp hK
  have hpos : 0 < S.relIndex K := Subgroup.index_pos (H := S.subgroupOf K)
  have hne : S.relIndex K ≠ 1 := by
    intro h1
    have heq := le_antisymm hSK (Subgroup.relIndex_eq_one.mp h1)
    rw [heq, hi] at hl
    exact (lt_irrefl k) hl
  have hdouble : 2 * Nat.card S ≤ Nat.card K := by
    rw [← index_card hSK]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsub : elements S ⊆ elements K := fun _ hx =>
    mem_elements.mpr (hSK (mem_elements.mp hx))
  have hcover : elements K \ elements S ⊆
      (elements P \ elements S).bipartiteAbove (fun U : Subgroup G => fun x => x ∈ U) K := by
    intro x hx
    obtain ⟨hxK, hxS⟩ := Finset.mem_sdiff.mp hx
    have hx' := mem_elements.mp hxK
    exact (Finset.mem_bipartiteAbove _).mpr
      ⟨Finset.mem_sdiff.mpr ⟨mem_elements.mpr (hKP hx'), hxS⟩, hx'⟩
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Finset.card_le_card hcover))
  rw [Finset.card_sdiff_of_subset hsub, card_elements, card_elements, ← index_card hKP,
    hi, mul_comm 2 k, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Double-count incidences with elements of P outside S. Each choice of
element allows us to replace S by a strictly larger subgroup. -/
private theorem layer_step {S P : Subgroup G} {k M : ℕ}
    (hl : k < S.relIndex P)
    (hnext : ∀ U : Subgroup G, S < U → U ≤ P → (layer U P k).card ≤ M) (h : S ≤ P) :
    (layer S P k).card ≤ 2 * k * M := by
  classical
  let A := layer S P k
  let B := elements P \ elements S
  let R (K : Subgroup G) (x : G) := x ∈ K
  have hlow : A.card * Nat.card P ≤ (2 * k) * ∑ K ∈ A, (B.bipartiteAbove R K).card := by
    rw [Finset.mul_sum, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro K hK
    exact layer_degree hl hK
  have hupp : ∑ x ∈ B, (A.bipartiteBelow R x).card ≤ B.card * M := by
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro x hx
    obtain ⟨hxP, hxS⟩ := Finset.mem_sdiff.mp hx
    have hlt : S < S ⊔ Subgroup.zpowers x := by
      refine lt_of_le_not_ge le_sup_left ?_
      intro hle
      exact hxS (mem_elements.mpr (hle (show x ∈ S ⊔ Subgroup.zpowers x from
        (le_sup_right : Subgroup.zpowers x ≤ S ⊔ Subgroup.zpowers x) (Subgroup.mem_zpowers x))))
    have hle : S ⊔ Subgroup.zpowers x ≤ P :=
      sup_le h (Subgroup.zpowers_le.mpr (mem_elements.mp hxP))
    refine le_trans (Finset.card_le_card ?_) (hnext _ hlt hle)
    intro K hK
    obtain ⟨hKA, hxK⟩ := (Finset.mem_bipartiteBelow R).mp hK
    obtain ⟨hSK, hKP, hi⟩ := mem_layer.mp hKA
    exact mem_layer.mpr ⟨sup_le hSK (Subgroup.zpowers_le.mpr hxK), hKP, hi⟩
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R] at hlow
  have hB : B.card ≤ Nat.card P := (Finset.card_le_card Finset.sdiff_subset).trans_eq
    (card_elements P)
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := P))
  calc
    _ ≤ _ := hlow
    _ ≤ (2 * k) * (B.card * M) := Nat.mul_le_mul_left _ hupp
    _ ≤ (2 * k) * (Nat.card P * M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
    _ = 2 * k * M * Nat.card P := by ring

private theorem layer_bound {S P : Subgroup G} {p e k r : ℕ} (hp : p.Prime)
    (hk : 0 < k) (h : S ≤ P) (he : S.relIndex P ∣ p ^ e)
    (hr : S.relIndex P ≤ p ^ r * k) :
    (layer S P k).card ≤ (2 * k) ^ r := by
  induction r generalizing S with
  | zero =>
    rw [pow_zero, one_mul] at hr
    rw [pow_zero]
    exact layer_top hk hr
  | succ r ih =>
    by_cases hl : S.relIndex P ≤ k
    · exact (layer_top hk hl).trans (Nat.one_le_pow _ _ (by omega))
    rw [pow_succ' (2 * k)]
    refine layer_step (lt_of_not_ge hl) ?_ h
    intro U hSU hUP
    have hprod := S.relIndex_mul_relIndex U P hSU.le hUP
    have hd : S.relIndex U ∣ p ^ e := (dvd_of_mul_right_eq _ hprod).trans he
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hjpos : j ≠ 0 := by
      intro hj0
      rw [hj0, pow_zero] at hj
      exact hSU.not_ge (Subgroup.relIndex_eq_one.mp hj)
    have hpU : p ≤ S.relIndex U := by
      rw [hj]
      exact Nat.le_self_pow hjpos _
    refine ih hUP ((Subgroup.relIndex_dvd_of_le_left P hSU.le).trans he) ?_
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    calc
      p * U.relIndex P ≤ S.relIndex U * U.relIndex P := Nat.mul_le_mul_right _ hpU
      _ = S.relIndex P := hprod
      _ ≤ p ^ (r + 1) * k := hr
      _ = p * (p ^ r * k) := by rw [pow_succ', mul_assoc]

/-- At upper index one there is only P, so its exponent can be replaced by zero. -/
private def cost (e j : ℕ) := if j = 0 then 0 else (j + 1) * (e - j)

private theorem quadratic (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

private theorem cost_bound {e j : ℕ} (hj : j ≤ e) :
    cost e j + e / 2 ≤ e + e ^ 2 / 4 := by
  have h : 4 * cost e j ≤ (e + 1) ^ 2 := by
    unfold cost
    split
    · simp
    · have ht := quadratic (j + 1) (e - j)
      rwa [show j + 1 + (e - j) = e + 1 by omega] at ht
  generalize cost e j = m at *
  have he : e = 2 * (e / 2) ∨ e = 2 * (e / 2) + 1 := by omega
  generalize e / 2 = r at *
  rcases he with h' | h' <;> rw [h'] at h ⊢ <;> ring_nf at h ⊢ <;> omega

private theorem count_layers (d : ℕ) (hd : 3 ≤ d) : 2 * (d + 1) ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    omega

private theorem sum_two (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), 2 ^ cost e j ≤ 2 ^ (e + e ^ 2 / 4) := by
  by_cases he : e ≤ 5
  · interval_cases e <;> decide
  let r := e + e ^ 2 / 4
  let d := e / 2
  have hd : d ≤ r := by unfold d r; omega
  have hcard : (Finset.range (e + 1)).card ≤ 2 ^ d := by
    rw [Finset.card_range]
    exact le_trans (by unfold d; omega) (count_layers d (by unfold d; omega))
  calc
    _ ≤ ∑ _j ∈ Finset.range (e + 1), 2 ^ (r - d) := by
      apply Finset.sum_le_sum
      intro j hj
      have hu := cost_bound (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact Nat.pow_le_pow_right (by decide) (by unfold r d; omega)
    _ = (Finset.range (e + 1)).card * 2 ^ (r - d) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ d * 2 ^ (r - d) := Nat.mul_le_mul_right _ hcard
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hd]

/-- After dividing by the target power of p, each summand decreases with p.
We clear the denominators to make this an integral comparison. -/
private theorem cost_sum (e : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∑ j ∈ Finset.range (e + 1), p ^ cost e j ≤ p ^ (e + e ^ 2 / 4) := by
  let r := e + e ^ 2 / 4
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ r from Nat.pow_pos (by decide))
  calc
    _ ≤ p ^ r * ∑ j ∈ Finset.range (e + 1), 2 ^ cost e j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hu := cost_bound (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      have hjr : cost e j ≤ r := by unfold r; omega
      calc
        2 ^ r * p ^ cost e j =
            2 ^ (r - cost e j) * (2 ^ cost e j * p ^ cost e j) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjr]
        _ ≤ p ^ (r - cost e j) * (2 ^ cost e j * p ^ cost e j) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _)
        _ = p ^ r * 2 ^ cost e j := by
          rw [mul_comm (2 ^ cost e j), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjr]
    _ ≤ p ^ r * 2 ^ r := Nat.mul_le_mul_left _ (sum_two e)
    _ = _ := mul_comm _ _

/-- A prime-power index bounds the number of intermediate subgroups, including
the two endpoints. The fourth power keeps the estimate integral. -/
theorem prime_bound (S P : Subgroup G) (h : S ≤ P) {p e : ℕ} (hp : p.Prime)
    (he : S.relIndex P = p ^ e) :
    Nat.card (Set.Icc S P) ^ 4 ≤ (p ^ e) ^ (e + 4) := by
  classical
  let L (j : ℕ) := layer S P (p ^ j)
  have hL (j : ℕ) (hj : j ∈ Finset.range (e + 1)) :
      (L j).card ≤ p ^ cost e j := by
    unfold cost
    split
    · rename_i hj0
      subst j
      rw [pow_zero]
      have ht : ∀ K ∈ L 0, K = P := by
        intro K hK
        obtain ⟨-, hKP, hi⟩ := mem_layer.mp hK
        rw [pow_zero] at hi
        exact le_antisymm hKP (Subgroup.relIndex_eq_one.mp hi)
      exact Finset.card_le_one.mpr fun K hK U hU => (ht K hK).trans (ht U hU).symm
    · have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hpow : S.relIndex P ≤ p ^ (e - j) * p ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj', he]
      calc
        (L j).card ≤ (2 * p ^ j) ^ (e - j) :=
          layer_bound hp (Nat.pow_pos hp.pos) h (dvd_of_eq he) hpow
        _ ≤ (p * p ^ j) ^ (e - j) := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp.two_le) _
        _ = p ^ ((j + 1) * (e - j)) := by rw [pow_mul, pow_succ']
  have hcover : Nat.card (Set.Icc S P) ≤ ((Finset.range (e + 1)).biUnion L).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card]
    apply Finset.card_le_card
    intro K hK
    obtain ⟨hSK, hKP⟩ := Set.mem_Icc.mp ((Set.Finite.mem_toFinset _).mp hK)
    have hd : K.relIndex P ∣ p ^ e := he ▸ Subgroup.relIndex_dvd_of_le_left P hSK
    obtain ⟨j, hj, hjK⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      mem_layer.mpr ⟨hSK, hKP, hjK⟩⟩
  have htotal := (hcover.trans Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum hL).trans (cost_sum e hp.two_le))
  refine le_trans (Nat.pow_le_pow_left htotal 4) ?_
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right hp.pos
  nlinarith [Nat.div_mul_le_self (e ^ 2) 4]

end

end Overgroups
