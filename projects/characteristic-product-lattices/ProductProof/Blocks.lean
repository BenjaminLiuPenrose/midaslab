module

public import ProductProof.Abstract

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


structure Block (H K : Type*) [Group H] [Group K] where
  a : H →* H
  b : K →* H
  c : H →* K
  d : K →* K
  row₁ : ∀ x y, Commute (a x) (b y)
  row₂ : ∀ x y, Commute (c x) (d y)
  regular : ∀ x y, a x * b y = 1 → c x * d y = 1 → x = 1 ∧ y = 1

namespace Block
def act (L : Block H K) : H × K →* H × K where
  toFun t := (L.a t.1 * L.b t.2, L.c t.1 * L.d t.2)
  map_one' := by simp
  map_mul' t u := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,Prod.mk_mul_mk,mul_assoc]
    rw [(L.row₁ u.1 t.2).left_comm,(L.row₂ u.1 t.2).left_comm]

variable [Finite H] [Finite K]

noncomputable def aut (L : Block H K) : H × K ≃* H × K := by
  have hi : Function.Injective L.act := by
    apply (injective_iff_map_eq_one L.act).mpr
    intro t ht
    have ha := congrArg Prod.fst ht
    have hb := congrArg Prod.snd ht
    obtain ⟨a,b⟩ := L.regular t.1 t.2 ha hb
    exact Prod.ext a b
  exact MulEquiv.ofBijective L.act ⟨hi,Finite.surjective_of_injective hi⟩

omit [Finite H] [Finite K] in
lemma represent (e : H × K ≃* H × K) :
    ∃ L : Block H K, ∀ t, L.act t = e t := by
  let u := e.toMonoidHom.comp (MonoidHom.inl H K)
  let v := e.toMonoidHom.comp (MonoidHom.inr H K)
  let f := MonoidHom.fst H K
  let g := MonoidHom.snd H K
  have m (x : H) (y : K) : u x * v y = e (x,y) := by
    change e (x,1) * e (1,y) = _
    rw [← map_mul]; simp
  have hc (x : H) (y : K) : Commute (u x) (v y) := by
    apply Commute.map (f := e)
    show (x, (1 : K)) * (1,y) = (1,y) * (x,1)
    simp
  refine ⟨⟨f.comp u, f.comp v,g.comp u,g.comp v,
    fun x y => (hc x y).map f,fun x y => (hc x y).map g,?_⟩,fun t => m _ _⟩
  intro x y a b
  have h : u x * v y = 1 := Prod.ext a b
  rw [m,← map_one e] at h
  exact Prod.mk.inj (e.injective h)

end Block

def NoMix (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ L : Block H K, (∀ y, L.b y = 1) ∧ (∀ x, L.c x = 1)

theorem diagonal_iff [Finite H] [Finite K] : Diagonal H K ↔ NoMix H K := by
  constructor
  · intro h L
    obtain ⟨u,v,e⟩ := h L.aut
    constructor
    · intro y
      have r := congrArg Prod.fst (e 1 y)
      change L.a 1 * L.b y = u 1 at r
      simpa using r
    · intro x
      have r := congrArg Prod.snd (e x 1)
      change L.c x * L.d 1 = v 1 at r
      simpa using r
  · intro h
    apply diagonal
    constructor
    · apply characteristic_iff_le_comap.mpr
      intro e
      obtain ⟨L,m⟩ := Block.represent e
      rintro ⟨x,y⟩ a
      change e (x,y) ∈ box (full H,zeroCh K)
      rw [← m]
      exact ⟨mem_top _,mem_bot.mpr (show L.c x * L.d y = 1 by
        rw [(h L).2,mem_bot.mp (show y ∈ (⊥ : Subgroup K) from a.2),map_one,one_mul])⟩
    · apply characteristic_iff_le_comap.mpr
      intro e
      obtain ⟨L,m⟩ := Block.represent e
      rintro ⟨x,y⟩ a
      change e (x,y) ∈ box (zeroCh H,full K)
      rw [← m]
      exact ⟨mem_bot.mpr (show L.a x * L.b y = 1 by
        rw [(h L).1,mem_bot.mp (show x ∈ (⊥ : Subgroup H) from a.1),map_one,one_mul]),mem_top _⟩
end CharProd
