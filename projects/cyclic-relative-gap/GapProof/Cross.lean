module

public import GapProof.CrossPrime
public import GapProof.Witness

@[expose] public section

/-!
# Excluding distinct-prime actions

The proof only needs three conjugates of the cyclic complement, instead of
the exact count of the conjugate pieces in the paper. Every other cyclic
subgroup outside the smaller product has weight at least one by inclusion
and exclusion among at most two maximal subgroups of a cyclic group.
-/

namespace Gap
namespace Cross

open Subgroup Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    {p q : ℕ} [primeP : Fact p.Prime] [primeQ : Fact q.Prime]
    {P Q B R : Subgroup G} {w : Subgroup G → ℚ}

/-- A cyclic subgroup of the product lies inside B or contains the prime-order factor.
In the second case its intersection with B determines it. -/
theorem upper (hr : (Nat.card R).Prime) (c : B ≤ centralizer (R:Set G))
    (co : (Nat.card R).Coprime (Nat.card B)) :
    (cyc (R ⊔ B)).card ≤ 2 * (cyc B).card := by
  have cb : R ≤ normalizer B :=
    (le_centralizer_iff.mp c).trans (centralizer_le_normalizer _)
  have cr : B ≤ normalizer R := c.trans (centralizer_le_normalizer _)
  have sm : ∀ S < R, S ≤ (⊥ : Subgroup G) := by
    intro S hs
    have h := (hr.eq_one_or_self_of_dvd _ (card_dvd_of_le hs.le)).resolve_right
      (card_lt_of_lt hs).ne
    exact ((eq_bot_iff_card S).mpr h).le
  have sub : cyc (R ⊔ B) ⊆ cyc B ∪ (cyc B).image (fun C => R ⊔ C) := by
    intro X hx
    obtain ⟨le,cy⟩ := mem_cyc.mp hx
    by_cases inside : X ≤ B
    · exact mem_union_left _ (mem_cyc.mpr ⟨inside,cy⟩)
    have le' : X ≤ B ⊔ R := le.trans (sup_comm R B).le
    have div := projects cb co.symm sm le' (by simpa only [sup_bot_eq] using inside)
    have norm : X ≤ normalizer R := le.trans (sup_le le_normalizer cr)
    have ri := absorb le' le_sup_right (card_join cb co.symm) co.symm
      (set_mul_normalizer_comm _ _ norm) div
    refine mem_union_right _ (mem_image.mpr ⟨B ⊓ X,
      mem_cyc.mpr ⟨inf_le_left,Subgroup.isCyclic_of_le inf_le_right⟩,?_⟩)
    apply le_antisymm (sup_le ri inf_le_right)
    intro z hz
    have e : z ∈ ((R ⊔ B : Subgroup G) : Set G) := le hz
    rw [coe_mul_of_right_le_normalizer_left R B cr] at e
    obtain ⟨r,rh,b,bh,rfl⟩ := Set.mem_mul.mp e
    exact mul_mem_sup rh ⟨bh,(X.mul_mem_cancel_left (ri rh)).mp hz⟩
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [two_mul]
  exact bound.trans (Nat.add_le_add_left card_image_le _)

/-- In the two-value situation there is no nontrivial coprime action of this type. -/
theorem no_action (hw : Rules w) (hne : p ≠ q) (hp : IsPGroup p P) (hq : IsPGroup q Q)
    (cq : IsCyclic Q) (hn : Q ≤ normalizer P) (act : ¬ Q ≤ centralizer (P:Set G))
    (small : ∀ B < Q, B ≤ centralizer (P:Set G)) : False := by
  have ne : Q ≠ ⊥ := fun h => act (h.le.trans bot_le)
  obtain ⟨B,bl,bm⟩ := coatom_p cq hq ne
  have pos := cyc_pos B
  have low := lower hw hne hp hq cq hn act bl bm
  have ag : AllGood (P ⊔ B) := by
    by_contra h
    rw [hw.total _ h] at low
    linarith
  have all : AllGood P := fun X hx => ag X (hx.trans le_sup_left)
  obtain ⟨R,rp,rc,rn,ra⟩ := prime_action hne hp hq cq hn act all
  have low' := lower hw hne (hp.to_le rp) hq cq rn ra bl bm
  have sr : R ⊔ B ≤ P ⊔ B := sup_le_sup_right rp B
  have ag' : AllGood (R ⊔ B) := fun X hx => ag X (hx.trans sr)
  rw [D_good hw ag'] at low'
  have c : B ≤ centralizer (R:Set G) := fun _ h => mem_centralizer_iff.mpr
    fun _ hx => mem_centralizer_iff.mp (small B bl h) _ (rp hx)
  have co := IsPGroup.coprime_card_of_ne _ _ hne R B (hp.to_le rp) (hq.to_le bl.le)
  have high := upper (rc.symm ▸ primeP.out) c co
  have he : ((cyc (R ⊔ B)).card : ℚ) ≤ 2 * (cyc B).card := by exact_mod_cast high
  linarith

end Cross

/-- A finite group with two relative cyclic degrees would be nilpotent. -/
theorem nilpotent {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    (w : Subgroup G → ℚ) (hw : Rules w) : Group.IsNilpotent G := by
  by_contra absent
  obtain ⟨p,q,hp,hq,P,Q,ne,pp,pq,cq,hn,act,small⟩ := witness absent
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact Cross.no_action hw ne pp pq cq hn act small

end Gap
