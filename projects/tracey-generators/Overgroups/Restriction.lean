module

public import Overgroups.Average
public import Overgroups.Sylow
public import Overgroups.Printed

@[expose] public section

/-!
# Counting complements by restriction to a Sylow subgroup

For complements containing H, the N-components of a short list of elements of a
Sylow subgroup determine the complement up to conjugation by N. We use only the
index of the intersection of two complements, without constructing a quotient.
-/

namespace Overgroups

open Subgroup ArithmeticFunction

variable {G : Type} [Group G] [Finite G] {p : ℕ}

/-- We need a Sylow subgroup generated over the part inside U by at most
the p-valuation of the index of U. -/
private theorem restricting_tuple (U : Subgroup G) (hp : p.Prime)
    (r : ℕ) (hr : U.index.factorization p ≤ r) :
    ∃ (P : Sylow p G) (g : Fin r → G), Relative (U ⊓ (P : Subgroup G)) P g := by
  let : Fact p.Prime := ⟨hp⟩
  let T : Sylow p U := Classical.arbitrary _
  obtain ⟨P, hP⟩ := T.exists_comap_subtype_eq
  have h : ¬ p ∣ (P : Subgroup G).relIndex U := by
    change ¬ p ∣ ((P : Subgroup G).comap U.subtype).index
    rw [hP]
    exact T.not_dvd_index
  refine ⟨P, relative_of_omega inf_le_right r ?_⟩
  rw [sylow_intersection_index P U h]
  change (p ^ U.index.factorization p).factorization.sum (fun _ k => k) ≤ r
  rw [← cardFactors_eq_sum_factorization, cardFactors_apply_prime_pow hp]
  exact hr

/-- For a subgroup X inside a complement M, adjoining N changes the ambient
group from M to G without changing the index. -/
private theorem complement_index {N M X : Subgroup G} [N.Normal]
    (hc : N.IsComplement' M) (hx : X ≤ M) : X.relIndex M = (N ⊔ X).index := by
  have hd : N ⊓ X = ⊥ := (hc.disjoint.mono_right hx).eq_bot
  have he := N.relIndex_mul_card X
  rw [hd, Subgroup.card_bot, mul_one] at he
  apply Nat.mul_right_cancel (show 0 < Nat.card X from Nat.card_pos)
  have hm := X.relIndex_mul_card M
  rw [inf_of_le_left hx] at hm
  rw [hm, mul_comm, ← he, ← Subgroup.relIndex_sup_left,
    Subgroup.relIndex_mul_index le_sup_left, hc.symm.index_eq_card]

/-- Count each fiber of the restriction data by recording a conjugating element. -/
private theorem count_by_conjugation {α : Type} [Finite α] (N : Subgroup G)
    {S : Set (Subgroup G)} (f : S → α)
    (h : ∀ M M' : S, f M = f M' →
      ∃ n : N, ∀ x : G, x ∈ M'.val ↔ (n : G)⁻¹ * x * (n : G) ∈ M.val) :
    Nat.card S ≤ Nat.card α * Nat.card N := by
  let r : S → Set.range f := Set.rangeFactorization f
  let chooseRep : Set.range f → S := fun y => y.property.choose
  have hr (M : S) : f (chooseRep (r M)) = f M := (r M).property.choose_spec
  choose n hn using fun M : S => h (chooseRep (r M)) M (hr M)
  let code : S → α × N := fun M => (f M, n M)
  have hi : Function.Injective code := by
    intro A B hab
    have he : r A = r B := Subtype.ext (congrArg Prod.fst hab)
    have hn' : n A = n B := congrArg Prod.snd hab
    apply Subtype.ext
    ext x
    rw [hn A x, hn B x, he, hn']
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective code hi

/-- The possible complements containing H can be bounded in terms of a single
prime valuation of the index of HN. -/
theorem complement_bound (N H : Subgroup G) [N.Normal] [IsMulCommutative N] {p b : ℕ}
    (hp : p.Prime) (hn : IsPGroup p N) (hb : (H ⊔ N).index.factorization p < b) :
    Nat.card {M : Subgroup G // H ≤ M ∧ N.IsComplement' M} ≤ Nat.card N ^ b := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, g, hg⟩ := restricting_tuple (H ⊔ N) hp (b - 1) (by omega)
  let S := {M : Subgroup G | H ≤ M ∧ N.IsComplement' M}
  have lifts (M : S) (i : Fin (b - 1)) : ∃ n : N, (n : G)⁻¹ * g i ∈ M.val := by
    obtain ⟨⟨n, m⟩, he⟩ := M.property.2.2 (g i)
    change (n : G) * (m : G) = g i at he
    refine ⟨n, ?_⟩
    rw [← he, inv_mul_cancel_left]
    exact m.property
  choose f hf using lifts
  have hc : Nat.card S ≤ Nat.card (Fin (b - 1) → N) * Nat.card N := by
    apply count_by_conjugation N f
    intro A B he
    apply complement_eq N A.val B.val hp hn A.property.2 B.property.2
    rw [complement_index A.property.2 inf_le_left]
    have hP : (P : Subgroup G) ≤ N ⊔ (A.val ⊓ B.val) := by
      apply hg.2
      · refine inf_le_left.trans (sup_le ?_ le_sup_left)
        exact (le_inf A.property.1 B.property.1).trans le_sup_right
      · intro i
        have hm : (f A i : G)⁻¹ * g i ∈ A.val ⊓ B.val :=
          ⟨hf A i, by rw [he]; exact hf B i⟩
        simpa only [mul_inv_cancel_left] using Subgroup.mul_mem_sup (f A i).property hm
    exact fun hd => P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hP))
  rw [Nat.card_fun, Nat.card_fin, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ b by omega)] at hc
  exact hc

end Overgroups
