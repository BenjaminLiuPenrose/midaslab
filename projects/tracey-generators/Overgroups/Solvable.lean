module

public import Overgroups.Main
public import Overgroups.Reduction
public import Overgroups.Lift
public import Overgroups.Restriction

@[expose] public section

/-! An independent proof of the relative generation estimate in solvable groups. -/
namespace Overgroups
open Subgroup

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]

/-- Relative generators in a finite solvable group, by lifting across one minimal
normal subgroup at a time. -/
theorem soluble_top (H : Subgroup G) (b : ℕ) (hb : ∀ p, H.index.factorization p ≤ b) :
    ∃ g : Fin (b + 1) → G, Relative H ⊤ g := by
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
      have hlt : Nat.card (G ⧸ N) < n := by
        rw [← hcard, N.card_eq_card_quotient_mul_card_subgroup]
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left ((N.one_lt_card_iff_ne_bot).mpr hne) (Nat.card_pos (α := G ⧸ N))
      let q := QuotientGroup.mk' N
      have he : (H.map q).index = (H ⊔ N).index := by
        rw [index_map, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N),
          index_top, mul_one, QuotientGroup.ker_mk']
      have hd := (Nat.factorization_le_iff_dvd (H ⊔ N).index_ne_zero H.index_ne_zero).mpr
        (Subgroup.index_dvd_of_le le_sup_left)
      have hb' : ∀ p, (H.map q).index.factorization p ≤ b := by
        rw [he]
        exact fun p => (hd p).trans (hb p)
      obtain ⟨x,hx⟩ := ih _ hlt (H.map q) hb' rfl
      obtain ⟨f,hf⟩ := lift_quotient H N hx
      by_cases hs : N ≤ H
      · rw [sup_of_le_left hs] at hf
        exact ⟨f,hf⟩
      have hdrop := (exponent_drop H N hp hn hs).trans_le (hb p)
      apply lift_relative N H hmin f hf
      exact (complement_bound N H hp hn hdrop).trans_lt
        (Nat.pow_lt_pow_right ((N.one_lt_card_iff_ne_bot).mpr hne) (Nat.lt_succ_self b))

theorem soluble_relative {L K : Subgroup G} (_h : L ≤ K) (b : ℕ)
    (hb : ∀ p, (L.relIndex K).factorization p ≤ b) :
    ∃ g : Fin (b + 1) → G, Relative L K g := by
  obtain ⟨g,hg⟩ := soluble_top (L.subgroupOf K) b hb
  refine ⟨fun i => (g i : G), fun i => (g i).property, ?_⟩
  intro U hl hu x hx
  have h₁ : L.subgroupOf K ≤ U.subgroupOf K := fun _ hy => hl (mem_subgroupOf.mp hy)
  have h₂ : (⊤ : Subgroup K) ≤ U.subgroupOf K := hg.2 _ h₁ (fun i => hu i)
  exact mem_subgroupOf.mp (h₂ (show (⟨x,hx⟩ : K) ∈ (⊤ : Subgroup K) from trivial))

/-- The quarter-exponent bound for every finite solvable group, with no
restriction on the prime factors of the index and no normality of H. -/
theorem quarter_solvable (H : Subgroup G) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (bigOmega H.index + 13) :=
  quarter_of_short H fun _ _ _ h => soluble_relative h
end Overgroups
