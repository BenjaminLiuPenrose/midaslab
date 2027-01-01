module

public import Overgroups.Solvable

@[expose] public section

/-!
# Distinct restrictions of complements to a central layer

Suppose N and A/N are minimal normal subgroups at their respective levels
and A centralizes N. The intersections of A with complements to N are normal.
Distinct intersections meet trivially, and together generate A.
-/

namespace Overgroups
open Subgroup

variable {G : Type} [Group G] {N A R S M M' : Subgroup G}

/-- A subgroup lying over the whole quotient and lying inside a complement
is already the entire restriction of that complement. -/
private theorem full_restriction [N.Normal] (h : N.IsComplement' M)
    (hle : R ≤ A ⊓ M) (hs : N ⊔ R = A) : R = A ⊓ M := by
  refine le_antisymm hle ?_
  intro x hx
  obtain ⟨n, hn, r, hr, rfl⟩ := mem_sup_of_normal_left.mp (hs.symm ▸ hx.1 : x ∈ N ⊔ R)
  have hnm : n ∈ M := (M.mul_mem_cancel_right (hle hr).2).mp hx.2
  have h1 : n = 1 := mem_bot.mp (h.disjoint.eq_bot ▸ (show n ∈ N ⊓ M from ⟨hn, hnm⟩))
  rwa [h1, one_mul]

private theorem restriction_data [N.Normal] [A.Normal]
    (ha : N ≤ A) (hcen : A ≤ centralizer (N : Set G)) (h : N.IsComplement' M) :
    (A ⊓ M).Normal ∧ N ⊔ (A ⊓ M) = A ∧ N ⊓ (A ⊓ M) = ⊥ := by
  refine ⟨?_, le_antisymm (sup_le ha inf_le_left) ?_, (h.disjoint.mono_right inf_le_right).eq_bot⟩
  · rw [← normalizer_eq_top_iff, ← top_le_iff, ← h.sup_eq_top]
    apply sup_le
    · exact (le_centralizer_iff.mpr (inf_le_left.trans hcen)).trans (centralizer_le_normalizer _)
    · exact (le_inf le_normalizer_of_normal M.le_normalizer).trans inf_normalizer_le_normalizer_inf
  · intro x hx
    have hm0 : x ∈ N ⊔ M := by rw [h.sup_eq_top]; exact mem_top _
    obtain ⟨n, hn, m, hm, rfl⟩ := mem_sup_of_normal_left.mp hm0
    exact mul_mem_sup hn ⟨(A.mul_mem_cancel_left (ha hn)).mp hx, hm⟩

private theorem distinct_meet [N.Normal] [A.Normal]
    (ha : N ≤ A) (hcen : A ≤ centralizer (N : Set G))
    (hamin : ∀ U : Subgroup G, U.Normal → N ≤ U → U ≤ A → U = N ∨ U = A)
    (h : N.IsComplement' M) (h' : N.IsComplement' M')
    (hne : A ⊓ M ≠ A ⊓ M') : (A ⊓ M) ⊓ (A ⊓ M') = ⊥ := by
  obtain ⟨hn, -, hd⟩ := restriction_data ha hcen h
  obtain ⟨hn', -, -⟩ := restriction_data ha hcen h'
  let T := (A ⊓ M) ⊓ (A ⊓ M')
  have ht : N ⊔ T = N ∨ N ⊔ T = A :=
    hamin _ inferInstance le_sup_left (sup_le ha (inf_le_left.trans inf_le_left))
  rcases ht with he | he
  · have hTN : T ≤ N := le_sup_right.trans he.le
    exact bot_unique ((le_inf hTN inf_le_left).trans hd.le)
  · exact (hne ((full_restriction h inf_le_left he).symm.trans
      (full_restriction h' inf_le_right he))).elim

private theorem distinct_join [N.Normal] [A.Normal]
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (ha : N ≤ A) (hcen : A ≤ centralizer (N : Set G))
    (h : N.IsComplement' M) (h' : N.IsComplement' M')
    (hne : A ⊓ M ≠ A ⊓ M') : (A ⊓ M) ⊔ (A ⊓ M') = A := by
  obtain ⟨hn, hs, -⟩ := restriction_data ha hcen h
  obtain ⟨hn', hs', -⟩ := restriction_data ha hcen h'
  let T := (A ⊓ M) ⊔ (A ⊓ M')
  have hTA : T ≤ A := sup_le inf_le_left inf_le_left
  rcases hmin (N ⊓ T) inferInstance inf_le_left with he | he
  · have hTM : T ≤ A ⊓ M := by
      intro x hx
      have hxa : x ∈ N ⊔ (A ⊓ M) := by rw [hs]; exact hTA hx
      obtain ⟨n, hn, r, hr, rfl⟩ := mem_sup_of_normal_left.mp hxa
      have hrT : r ∈ T := (show A ⊓ M ≤ T from le_sup_left) hr
      have hnT : n ∈ T := (T.mul_mem_cancel_right hrT).mp hx
      have h1 := mem_bot.mp (he ▸ (show n ∈ N ⊓ T from ⟨hn, hnT⟩))
      rwa [h1, one_mul]
    exact (hne (full_restriction h (le_sup_right.trans hTM) hs').symm).elim
  · have hNT : N ≤ T := he.ge.trans inf_le_right
    exact le_antisymm hTA (hs.ge.trans (sup_le hNT le_sup_left))


private theorem index_of_split [R.Normal] (hs : R ⊔ S = A) (hd : R ⊓ S = ⊥) :
    R.relIndex A = Nat.card S := by
  rw [← hs, relIndex_sup_left]
  have he := R.relIndex_mul_card S
  rwa [hd, card_bot, mul_one] at he

private theorem distinct_supplement [N.Normal] [A.Normal]
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (ha : N ≤ A) (hcen : A ≤ centralizer (N : Set G))
    (hamin : ∀ U : Subgroup G, U.Normal → N ≤ U → U ≤ A → U = N ∨ U = A)
    (h : N.IsComplement' M) (h' : N.IsComplement' M')
    (hne : A ⊓ M ≠ A ⊓ M') :
    ∃ U : Subgroup G, N ≤ U ∧ U ≠ ⊤ ∧ U ⊔ A = ⊤ ∧ N.relIndex A = Nat.card N := by
  obtain ⟨hn, hs, hd⟩ := restriction_data ha hcen h
  obtain ⟨-, hs', hd'⟩ := restriction_data ha hcen h'
  have hmeet := distinct_meet ha hcen hamin h h' hne
  have hjoin := distinct_join hmin ha hcen h h' hne
  let U := N ⊔ (M ⊓ M')
  refine ⟨U, le_sup_left, ?_, ?_, ?_⟩
  · intro he
    have hl : M ⊓ M' = ⊤ ⊓ M := full_restriction h (le_inf le_top inf_le_left) he
    have hr : M ⊓ M' = ⊤ ⊓ M' := full_restriction h' (le_inf le_top inf_le_right) he
    have heq : M = M' := by simpa using hl.symm.trans hr
    exact hne (by rw [heq])
  · apply top_unique
    rw [← h.sup_eq_top]
    refine sup_le (ha.trans le_sup_right) ?_
    intro x hx
    have hx' : x ∈ N ⊔ M' := by rw [h'.sup_eq_top]; exact mem_top _
    obtain ⟨n, hnN, y, hy, he⟩ := mem_sup_of_normal_left.mp hx'
    have hnA : n ∈ (A ⊓ M) ⊔ (A ⊓ M') := by rw [hjoin]; exact ha hnN
    obtain ⟨r, hr, s, hs, hrn⟩ := mem_sup_of_normal_left.mp hnA
    have heq : r * (s * y) = x := by rw [← mul_assoc, hrn, he]
    have hsy : s * y ∈ M := (M.mul_mem_cancel_left hr.2).mp (heq.symm ▸ hx)
    have hsyU : s * y ∈ U := (show M ⊓ M' ≤ U from le_sup_right) ⟨hsy, M'.mul_mem hs.2 hy⟩
    rw [← heq, sup_comm]
    exact mul_mem_sup hr.1 hsyU
  · exact (index_of_split hs' hd').trans ((index_of_split hjoin hmeet).symm.trans
      (index_of_split ((sup_comm _ _).trans hs) ((inf_comm _ _).trans hd)))

/-- A fixed coset in A outside N meets each restriction at one element.
Different restrictions give different elements by triviality of their meet. -/
theorem count_restrictions [Finite G] (N A : Subgroup G)
    [N.Normal] [A.Normal] [IsMulCommutative N]
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (ha : N < A)
    (hamin : ∀ U : Subgroup G, U.Normal → N ≤ U → U ≤ A → U = N ∨ U = A)
    (hcen : A ≤ Subgroup.centralizer (N : Set G)) :
    let f := fun M : {M : Subgroup G // N.IsComplement' M} => A ⊓ M.val
    Nat.card (Set.range f) ≤ Nat.card N ∧
      (1 < Nat.card (Set.range f) →
        ∃ U : Subgroup G, N ≤ U ∧ U ≠ ⊤ ∧ U ⊔ A = ⊤ ∧ N.relIndex A = Nat.card N) := by
  classical
  intro f
  obtain ⟨x, hA, hN⟩ := IsConcreteLE.exists_of_lt ha
  have hex (R : Set.range f) : ∃ n : N, (n : G)⁻¹ * x ∈ R.val := by
    obtain ⟨M, hM⟩ := R.property
    have hsup : N ⊔ R.val = A := by
      rw [← hM]
      exact (restriction_data ha.le hcen M.property).2.1
    have hx : x ∈ N ⊔ R.val := by rw [hsup]; exact hA
    obtain ⟨n, hn, r, hr, rfl⟩ := mem_sup_of_normal_left.mp hx
    exact ⟨⟨n, hn⟩, by simpa using hr⟩
  choose a ha' using hex
  constructor
  · apply Nat.card_le_card_of_injective a
    intro R S he
    by_contra hne
    obtain ⟨M, hM⟩ := R.property
    obtain ⟨M', hM'⟩ := S.property
    have hne' : A ⊓ M.val ≠ A ⊓ M'.val :=
      fun h => hne (Subtype.ext (hM.symm.trans (h.trans hM')))
    have hbot : R.val ⊓ S.val = ⊥ := by
      rw [← hM, ← hM']
      exact distinct_meet ha.le hcen hamin M.property M'.property hne'
    have hx : (a R : G)⁻¹ * x ∈ R.val ⊓ S.val := ⟨ha' R, he.symm ▸ ha' S⟩
    rw [hbot, mem_bot, inv_mul_eq_one] at hx
    exact hN (hx ▸ (a R).property)
  · intro hcard
    have : Nontrivial (Set.range f) := Finite.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨R, S, hne⟩ := exists_pair_ne (Set.range f)
    obtain ⟨M, hM⟩ := R.property
    obtain ⟨M', hM'⟩ := S.property
    exact distinct_supplement hmin ha.le hcen hamin M.property M'.property
      (fun h => hne (Subtype.ext (hM.symm.trans (h.trans hM'))))

end Overgroups
