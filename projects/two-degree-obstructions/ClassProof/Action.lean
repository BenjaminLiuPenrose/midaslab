module

public import ClassProof.Nilpotent
public import ClassProof.Prime
public import ClassProof.Minimal
public import ClassProof.Preserve

@[expose] public section

namespace Rel

open Subgroup hiding commutator
open scoped Pointwise Classical

/-- An action on a derived subgroup of prime order, with a cyclic acting
group of coprime prime-power order. Its generator acts with order q. -/
theorem action_of_two {G : Type} [Group G] [Finite G]
    (two : (Set.range (sd (G:=G))).ncard = 2) :
    ∃ (p q : ℕ) (_ : p.Prime) (_ : q.Prime) (x y : G),
      p ≠ q ∧ x ∈ commutator G ∧ orderOf x = p ∧ IsPGroup q (zpowers y) ∧
        y ∈ normalizer (zpowers x : Set G) ∧ ¬ Commute y x ∧ Commute (y^q) x := by
  have no : ¬ Group.IsNilpotent G := fun _ => answer G two
  obtain ⟨p,q,hp,hq,a,b,ne,der,pa,qb,fail⟩ := moved no
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have sub := zpowers_le_of_mem der
  have stable (X : Subgroup G) (h : X ≤ zpowers a) :
      zpowers b ≤ normalizer (X : Set G) :=
    preserves ne X _ (pa.to_le h) qb (derived_permutable two X (pa.to_le h) (h.trans sub))
  obtain ⟨x,hx,y,hy,ord,ny,cy⟩ := minimal_action ne _ _ pa qb stable
    (mem_zpowers a) (mem_zpowers b) fail
  exact ⟨p,q,hp,hq,x,y,ne,sub hx,ord,qb.to_le (zpowers_le_of_mem hy),
    stable _ (zpowers_le_of_mem hx) hy,ny,cy⟩

end Rel
