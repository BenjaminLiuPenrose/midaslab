module

public import GapProof.Count

@[expose] public section

/-!
# The faithful coset action in a product of cyclic groups

If the cyclic group A is transitive on the cosets of a core-free cyclic
maximal subgroup M, then A is normal and has no nontrivial proper
subgroup. Its nonidentity elements exhaust the derangements.
-/

namespace Gap.ChainAux

open Subgroup
open scoped Pointwise Classical

variable {G : Type} [Group G] {A M : Subgroup G}

private theorem commute_of_mem {U : Subgroup G} (hc : IsCyclic U)
    {x y : G} (hx : x ∈ U) (hy : y ∈ U) : Commute x y :=
  congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨x,hx⟩ : U) ⟨y,hy⟩)

/-- An element of an abelian transitive subgroup fixing a point acts trivially. -/
theorem stabilizes_all (ha : IsCyclic A)
    (full : ∀ g : G, ∃ x ∈ A, ∃ y ∈ M, x*y=g) : A ⊓ M ≤ M.normalCore := by
  intro a h g
  obtain ⟨x,hx,y,hy,eq⟩ := full g⁻¹
  have eg : g = y⁻¹*x⁻¹ := by rw [← mul_inv_rev,eq,inv_inv]
  have he : x⁻¹ * a * x = a := by
    rw [(commute_of_mem ha (A.inv_mem hx) h.1).eq,mul_assoc,inv_mul_cancel,mul_one]
  have e : g*a*g⁻¹ = y⁻¹*(x⁻¹*a*x)*y := by rw [eg]; group
  rw [e,he]
  exact M.mul_mem (M.mul_mem (M.inv_mem hy) h.2) hy

private theorem separation [Finite G] (hm : IsCoatom M) (hc : M.normalCore = ⊥) (hcy : IsCyclic M)
    (a : G) (ha : a ∈ M) (hne : a ∉ (⊥ : Subgroup G)) (g : G) (hg : g*a*g⁻¹ ∈ M) :
    g ∈ M := by
  let e := MulAut.conj g
  let V := M.map e.toMonoidHom
  have hv : IsCyclic V := (e.subgroupMap M).isCyclic.mp hcy
  have zv : e a ∈ V := mem_map_of_mem e.toMonoidHom ha
  have zm : e a ∈ M := hg
  have lem : M ≤ centralizer {e a} :=
    fun _ h => mem_centralizer_singleton_iff.mpr (commute_of_mem hcy h zm)
  have lev : V ≤ centralizer {e a} :=
    fun _ h => mem_centralizer_singleton_iff.mpr (commute_of_mem hv h zv)
  have he : M = centralizer {e a} := by
    rcases lem.eq_or_lt with eq|lt
    · exact eq
    have ht := hm.2 _ lt
    have hz : e a ∈ M.normalCore := by
      intro x
      have hx : x ∈ centralizer {e a} := ht.symm ▸ mem_top _
      rw [(mem_centralizer_singleton_iff.mp hx).eq,mul_inv_cancel_right]
      exact zm
    rw [hc,mem_bot,e.map_eq_one_iff] at hz
    exact (hne hz).elim
  have hle : V ≤ M := he.symm ▸ lev
  have eq : V = M := eq_of_le_of_card_ge hle (card_map_of_injective (f := e.toMonoidHom)
    (K := M) e.injective).ge
  have hg' := (mem_normalizer_iff_map_conj_eq (H:=M) (g:=g)).mpr eq
  have hn : ¬ M.Normal := by
    intro h
    rw [normalCore_eq_self] at hc
    exact hne (hc ▸ ha)
  rwa [maximal_self hm hn] at hg'

variable [Finite G]

/-- The complement of the conjugates of M minus the identity is exactly A. -/
private theorem regular_normal (ha : IsCyclic A)
    (full : ∀ g : G, ∃ x ∈ A, ∃ y ∈ M, x*y=g)
    (hm : IsCoatom M) (hc : M.normalCore = ⊥) (hcy : IsCyclic M) : A.Normal := by
  have hcount := spread_card M ⊥ bot_le (separation hm hc hcy)
  rw [Subgroup.card_bot,Nat.mul_sub,Nat.mul_one,M.index_mul_card] at hcount
  have n : M.index ≤ Nat.card A := by
    rw [M.index_eq_card]
    apply Nat.card_le_card_of_surjective (fun a : A => ((a:G) : G ⧸ M))
    intro q
    obtain ⟨x,hx,y,hy,e⟩ := full q.out
    refine ⟨⟨x,hx⟩,?_⟩
    have he : (x : G ⧸ M) = (q.out : G ⧸ M) := QuotientGroup.eq.mpr (by
      rw [← e,inv_mul_cancel_left]; exact hy)
    simpa only [Quotient.out_eq] using he
  have sub : (A : Set G) ⊆ (spread M ⊥)ᶜ := by
    rintro _ h ⟨g,a,ha',hn,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := full g
    have hxy : y*a*y⁻¹ ∈ A := by
      have he : y*a*y⁻¹ = x⁻¹*(x*y*a*(x*y)⁻¹)*x := by group
      rw [he]
      exact A.mul_mem (A.mul_mem (A.inv_mem hx) h) hx
    have hz := stabilizes_all ha full (show y*a*y⁻¹ ∈ A ⊓ M from
      ⟨hxy, M.mul_mem (M.mul_mem hy ha') (M.inv_mem hy)⟩)
    rw [hc,mem_bot] at hz
    exact hn ((MulAut.conj y).map_eq_one_iff.mp hz)
  have eq : (A:Set G) = (spread M ⊥)ᶜ := by
    apply Set.eq_of_subset_of_ncard_le sub
    rw [Set.ncard_compl]
    change Nat.card G - _ ≤ Nat.card A
    omega
  constructor
  intro a h g
  change _ ∈ (A:Set G)
  rw [eq]
  rintro ⟨x,b,hb,hb',e⟩
  apply sub h
  refine ⟨g⁻¹*x,b,hb,hb',?_⟩
  calc
    _ = g⁻¹*(x*b*x⁻¹)*g := by group
    _ = _ := by rw [e]; group

/-- Subgroups of a finite normal cyclic subgroup are normal. -/
private theorem normal_sub {C : Subgroup G} (ha : IsCyclic A) (hn : A.Normal)
    (hl : C ≤ A) : C.Normal := by
  apply normal_iff_map_conj_eq.mpr
  intro g
  let e := MulAut.conj g
  let V := C.map e.toMonoidHom
  have hv : V ≤ A := by
    rw [← Normal.map_conj_eq A g]
    exact map_mono hl
  have he : V.subgroupOf A = C.subgroupOf A := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (subgroupOfEquivOfLe hv).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hl).toEquiv]
    exact card_map_of_injective (f:=e.toMonoidHom) e.injective
  have eq := congrArg (Subgroup.map A.subtype) he
  rw [map_subgroupOf_eq_of_le hv,map_subgroupOf_eq_of_le hl] at eq
  exact eq

theorem regular_simple (ha : IsCyclic A)
    (full : ∀ g : G, ∃ x ∈ A, ∃ y ∈ M, x*y=g)
    (hm : IsCoatom M) (hc : M.normalCore = ⊥) (hcy : IsCyclic M)
    {C : Subgroup G} (hlt : C < A) : C ≤ M := by
  have hn := normal_sub ha (regular_normal ha full hm hc hcy) hlt.le
  by_contra h
  have ht : C ⊔ M = ⊤ := hm.2 _ (lt_of_le_not_ge le_sup_right (fun t => h (le_sup_left.trans t)))
  apply hlt.not_ge
  intro a hA
  have hm' : a ∈ ((C ⊔ M : Subgroup G) : Set G) := by rw [ht]; trivial
  rw [normal_mul] at hm'
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hm'
  have hz := stabilizes_all ha full (show y ∈ A ⊓ M from
    ⟨(A.mul_mem_cancel_left (hlt.le hx)).mp hA,hy⟩)
  rw [hc,mem_bot] at hz
  rwa [hz,mul_one]

end Gap.ChainAux
