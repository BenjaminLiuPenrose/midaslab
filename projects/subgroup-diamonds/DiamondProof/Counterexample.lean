module

public import DiamondProof.Traversal
public import DiamondProof.Subgroups
public import DiamondProof.Sort

@[expose] public section

/-! Exact numbers of unordered diamonds and of convex diamonds in the
subgroup lattices of (C₄)³ and C₈ × (C₂)³. All four cardinalities are
computed using the order on the actual additive subgroups. -/
namespace Diamonds
namespace Count
open scoped Classical

variable {L : Type*} [Lattice L] {l cells : List ℕ}

theorem Table.hit_iff (t : Table L l) (a b c : L) (want : Bool) :
    hit want (rows l) (t.rep a) (t.rep b) (t.rep c) = true ↔ Good want a b c := by
  cases want <;> simp [hit, choose, Good, t.valid_iff, t.tight_iff]

theorem Table.bij (t : Table L l) (hs : Inc (rows l))
    (hg : grading cells (rows l) = true) (want : Bool) :
    Set.BijOn (Finset.map t.name) {s : Finset L | HasDiamond want s}
       (↑(three want (rows l) cells (rows l)).toFinset : Set (Finset ℕ)) := by
  refine ⟨?_, (Finset.map_injective t.name).injOn, ?_⟩
  · intro s h
    obtain ⟨a,b,c,rfl,h₁,h₂,h₃⟩ := (sorted_iff t.name s want).mp h
    simp only [Finset.mem_coe, List.mem_toFinset, Finset.map_insert, Finset.map_singleton]
    apply (mem_three hg hs (List.Subset.refl _)).mpr
    exact ⟨t.rep a,t.rep_mem a,t.rep b,t.rep_mem b,t.rep c,t.rep_mem c,
      h₁,h₂,rfl,(t.hit_iff a b c want).mpr h₃⟩
  · intro s h
    simp only [Finset.mem_coe, List.mem_toFinset] at h
    obtain ⟨x,hx,y,hy,z,hz,h₁,h₂,rfl,h₃⟩ := (mem_three hg hs (List.Subset.refl _)).mp h
    obtain ⟨a,rfl⟩ := t.onto hx
    obtain ⟨b,rfl⟩ := t.onto hy
    obtain ⟨c,rfl⟩ := t.onto hz
    refine ⟨{a,b,c}, (sorted_iff t.name _ want).mpr
      ⟨a,b,c,rfl,h₁,h₂,(t.hit_iff a b c want).mp h₃⟩, ?_⟩
    simp

theorem Table.count (t : Table L l) (hs : l.Pairwise (· < ·))
    (hg : grading cells (rows l) = true) (want : Bool) :
    number L want = ((outer (rows l) cells (rows l)).filter (choose want)).length := by
  have hi : Inc (rows l) := List.pairwise_map.mpr hs
  calc
    number L want =
        Nat.card ↥(three want (rows l) cells (rows l)).toFinset :=
      Nat.card_congr (t.bij hi hg want).equiv
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe,
          List.toFinset_card_of_nodup (nodup_three hg hi (List.Subset.refl _)), three_length]

theorem Table.result (t : Table L l) (hs : l.Pairwise (· < ·))
    (hg : grading cells (rows l) = true) :
    (dm L, convexDiamonds L) = answer l cells := by
  rw [dm, convexDiamonds, t.count hs hg false, t.count hs hg true, answer, tally,
      List.count_eq_length_filter]
  simp [choose]
  rfl

end Count

open Diamonds.Count

theorem countA :
    dm (AddSubgroup groupA) = 861 ∧ convexDiamonds (AddSubgroup groupA) = 189 := by
  obtain ⟨e,h⟩ := subgroupsA
  have he := (Table.mk e h).result strictA gradeA
  rw [answerA] at he
  exact Prod.mk.inj he

theorem countB :
    dm (AddSubgroup groupB) = 2177 ∧ convexDiamonds (AddSubgroup groupB) = 497 := by
  obtain ⟨e,h⟩ := subgroupsB
  have he := (Table.mk e h).result strictB gradeB
  rw [answerB] at he
  exact Prod.mk.inj he

end Diamonds
