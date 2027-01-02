module

public import ProductProof.Factors

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


lemma quiet (d : Diagonal H K) : Silent H K := by
  intro f hf a
  obtain ⟨u,v,h⟩ := d (shear f hf)
  have e := congrArg Prod.snd (h a 1)
  change f a * 1 = v 1 at e
  simpa using e

lemma diagonal_swap (d : Diagonal H K) : Diagonal K H := by
  intro e
  obtain ⟨u,v,h⟩ := d (flip e)
  refine ⟨v,u,fun a b => ?_⟩
  have h₁ := congrArg Prod.snd (h b a)
  have h₂ := congrArg Prod.fst (h b a)
  exact Prod.ext h₁ h₂

lemma disjoint_swap (h : DisjointFactors H K) : DisjointFactors K H := by
  intro A B ha hb e a ma
  have eq := h B A hb ha e.symm _ (e ⟨a,ma⟩).property
  have q : e ⟨a,ma⟩ = 1 := Subtype.ext eq
  rw [← map_one e] at q
  exact congrArg Subtype.val (e.injective q)

lemma stays (dis : DisjointFactors H K) (s : Silent H K) (t : Silent K H)
    (e : H × K ≃* H × K) (a : H) : (e (a,1)).2 = 1 := by
  obtain ⟨b,hb⟩ := project s e a
  have z := dis _ _ (direct_across s e) (direct_across t (flip e.symm))
    (swap_across e).some b ((across_iff _ _).mpr (congrArg Prod.fst hb))
  rw [z] at hb
  rw [show e (1,1) = 1 from map_one e] at hb
  exact (congrArg Prod.snd hb).symm

theorem factor_test [Finite H] [Finite K] (dis : DisjointFactors H K) :
    Diagonal H K ↔ Silent H K ∧ Silent K H := by
  refine ⟨fun d => ⟨quiet d,quiet (diagonal_swap d)⟩,?_⟩
  rintro ⟨s,t⟩
  apply diagonal
  constructor
  · apply characteristic_iff_le_comap.mpr
    intro e
    rintro ⟨x,y⟩ m
    have eq : y = 1 := mem_bot.mp m.2
    subst y
    exact ⟨mem_top _,mem_bot.mpr (stays dis s t e x)⟩
  · apply characteristic_iff_le_comap.mpr
    intro e
    rintro ⟨x,y⟩ m
    have eq : x = 1 := mem_bot.mp m.1
    subst x
    exact ⟨mem_bot.mpr (stays (disjoint_swap dis) t s (flip e) y),mem_top _⟩

/-- Tărnăuceanu (2013), Problem 4, including abstract lattice isomorphisms. -/
theorem product_lattice [Finite H] [Finite K] (dis : DisjointFactors H K) :
    Nonempty (Ch (H × K) ≃o Ch H × Ch K) ↔
      (Silent H K ∧ Silent K H) ∧ NoCommon H K := by
  rw [isomorphism,← diagonal_iff,factor_test dis]

end CharProd
