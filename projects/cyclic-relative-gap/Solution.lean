module

public import GapProof.Residue
public import GapProof.Chain
public import GapProof.Cross
public import GapProof.Two
public import GapProof.Degrees

@[expose] public section

/-!
# A gap for relative cyclic subgroup commutativity degrees

Lazorec's Conjecture 3.10 (Filomat, 2019), with an explicit third-value consequence.
-/

namespace Gap

open scoped Pointwise Classical

/-- No finite group has exactly two relative cyclic subgroup commutativity degrees. -/
theorem answer (G : Type) [Group G] [Finite G] :
    (Set.range (csd (G:=G))).ncard ≠ 2 := by
  intro h
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨w,hw,A,B,ca,cb,bad⟩ := rules_of_two (fun {_} _ {_ _ _} => perm_down) h
  have : Group.IsNilpotent G := nilpotent w hw
  obtain ⟨p,hp,P,X,Y,hx,hy,cx,cy,fail⟩ := local_pair A B ca cb bad
  let : Fact p.Prime := ⟨hp⟩
  by_cases he : p = 2
  · subst p
    exact fail (two_case w hw P P.isPGroup X Y hx hy cx cy)
  exact fail (odd_case w hw Degrees.card_cyc he P X Y hx hy cx cy)

/-- Any two cyclic subgroups that fail to permute guarantee a proper subgroup
whose relative cyclic degree differs from one and from that of the whole group. -/
theorem third_value (G : Type) [Group G] [Finite G]
    (A B : Subgroup G) (ca : IsCyclic A) (cb : IsCyclic B)
    (hf : (A : Set G) * (B : Set G) ≠ (B : Set G) * (A : Set G)) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ csd H ≠ 1 ∧ csd H ≠ csd (⊤ : Subgroup G) := by
  let := Fintype.ofFinite (Subgroup G)
  have ne : csd (⊤ : Subgroup G) ≠ 1 :=
    (Degrees.imperfect (fun good => hf (good A le_top ca B cb))).ne
  have hb : csd (⊥ : Subgroup G) = 1 := by
    apply Degrees.perfect
    intro X hx _
    rw [le_bot_iff.mp hx]
    exact Degrees.bot_good
  by_contra! hn
  apply answer G
  refine Set.ncard_eq_two.mpr ⟨1,csd (⊤ : Subgroup G),ne.symm,?_⟩
  ext t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro ⟨H,rfl⟩
    by_cases h : H = ⊤
    · exact Or.inr (by rw [h])
    exact or_iff_not_imp_left.mpr (hn H h)
  · rintro (rfl | rfl)
    · exact ⟨⊥,hb⟩
    · exact ⟨⊤,rfl⟩

end Gap
