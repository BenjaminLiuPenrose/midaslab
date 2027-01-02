module

public import MeasureProof.Roots

@[expose] public section
open Subgroup

namespace CD

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]


noncomputable def measure (H : Subgroup G) : ℕ :=
  Nat.card H * Nat.card (centralizer (H : Set G))

def Two (G : Type*) [Group G] : Prop :=
  (Set.range (measure (G := G))).ncard = 2

lemma two_iff {a b : ℕ} (hne : a ≠ b)
    (ha : a ∈ Set.range (measure (G := G)))
    (hb : b ∈ Set.range (measure (G := G))) :
    Two G ↔ ∀ H : Subgroup G, measure H = a ∨ measure H = b := by
  constructor
  · intro h H
    obtain ⟨x,y,_,e⟩ := Set.ncard_eq_two.mp h
    have hm : measure H ∈ Set.range (measure (G := G)) := ⟨H,rfl⟩
    rw [e] at ha hb hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb hm
    grind
  · intro h
    apply Set.ncard_eq_two.mpr
    refine ⟨a,b,hne,Set.ext fun x => ?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨H,rfl⟩
      exact h H
    · rintro (rfl | rfl) <;> assumption

variable [Finite G]

lemma extremes (z : G) (hz : z ∈ center G) (ho : orderOf z = p) :
    Two G ↔ ∀ H : Subgroup G, measure H = Nat.card G ∨ measure H = p * Nat.card G := by
  have ne := Nat.mul_lt_mul_of_pos_right hp.out.one_lt (Nat.card_pos (α := G))
  rw [one_mul] at ne
  apply two_iff ne.ne
  · refine ⟨⊥,?_⟩
    rw [measure, card_bot, one_mul, centralizer_eq_top_iff_subset.mpr
      (show ((⊥ : Subgroup G) : Set G) ⊆ center G from (show (⊥ : Subgroup G) ≤ center G from bot_le)),card_top]
  · refine ⟨zpowers z,?_⟩
    rw [measure, Nat.card_zpowers,ho,centralizer_eq_top_iff_subset.mpr
      (show (zpowers z : Set G) ⊆ center G from zpowers_le.mpr hz),card_top]

lemma low (z : G) (hz : z ∈ center G) (ho : orderOf z = p) (h : Two G)
    {B : Subgroup G} (hb : z ∉ B) : measure B = Nat.card G := by
  let D := B ⊔ zpowers z
  have lt : B < D := lt_of_le_not_ge le_sup_left
    (fun e => hb (e ((show zpowers z ≤ D from le_sup_right) (mem_zpowers z))))
  have ce : centralizer (D : Set G) = centralizer (B : Set G) := by
    refine le_antisymm (centralizer_le lt.le) (le_centralizer_iff.mpr (sup_le ?_ ?_))
    · exact le_centralizer_iff.mp le_rfl
    · exact (zpowers_le.mpr hz).trans (center_le_centralizer _)
  have e : measure B < measure D := by
    rw [measure,measure,ce]
    exact Nat.mul_lt_mul_of_pos_right (card_lt_of_lt lt) Nat.card_pos
  have hi := (extremes z hz ho).mp h
  have := Nat.mul_lt_mul_of_pos_right hp.out.one_lt (Nat.card_pos (α := G))
  rw [one_mul] at this
  rcases hi D with d|d <;> rcases hi B with b|b <;> omega

lemma maximal_missing (z : G) (hz : z ≠ 1) :
    ∃ B : Subgroup G, B ≤ centralizer (B : Set G) ∧ z ∉ B ∧
    ∀ D : Subgroup G, B < D → D ≤ centralizer (D : Set G) → z ∈ D := by
  classical
  let S := {B : Subgroup G | B ≤ centralizer (B : Set G) ∧ z ∉ B}
  obtain ⟨B,hB,hm⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite S)
    ⟨⊥,bot_le,fun h => hz (mem_bot.mp h)⟩
  exact ⟨B,hB.1,hB.2, fun D hd he => by
    by_contra h
    exact hd.not_ge (hm (show D ∈ S from ⟨he,h⟩) hd.le)⟩

end CD
