module

public import ClassProof.NormalMax

@[expose] public section

namespace Gap
open Subgroup
open scoped Classical
variable {G : Type} [Group G] [Finite G]

private def ActionPair (K : Type) [Group K] : Prop :=
  ∃ (p q : ℕ) (_ : p.Prime) (_ : q.Prime) (P Q : Subgroup K),
    p ≠ q ∧ IsPGroup p P ∧ IsPGroup q Q ∧ Q ≤ normalizer P ∧ ¬ Q ≤ centralizer (P : Set K)

private theorem sylow_cover {K : Type} [Group K] [Finite K] (L : Subgroup K)
    (h : ∀ p : ℕ, ∀ _ : Fact p.Prime, ∀ P : Sylow p K, (P:Subgroup K) ≤ L) : L = ⊤ := by
  apply Subgroup.index_eq_one.mp
  by_contra ne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p K := Classical.arbitrary _
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le (h p ‹_› P)))

private theorem minimal_action (hn : ¬ Group.IsNilpotent G)
    (hs : ∀ M : Subgroup G, M ≠ ⊤ → Group.IsNilpotent M) : ActionPair G := by
  have absent : ¬ ∀ (q : ℕ) (_ : Fact q.Prime) (Q : Sylow q G), (Q:Subgroup G).Normal :=
    mt (Group.isNilpotent_of_finite_tfae (G:=G) |>.out 1 4).mpr hn
  push Not at absent
  obtain ⟨q,hq,Q,hQ⟩ := absent
  have : Nontrivial G := by
    by_contra! h
    have e : (Q:Subgroup G) = ⊤ := Subsingleton.elim _ _
    rw [e] at hQ
    exact hQ inferInstance
  obtain ⟨M,hm,hM⟩ := normal_max hs
  have nil := hs M hm.1
  have out : ¬ (Q:Subgroup G) ≤ M := by
    intro h
    have ok : (Q:Subgroup G).subgroupOf M |>.Normal := (inferInstance : (Q.subtype h : Subgroup M).Normal)
    have ht : normalizer ((Q:Subgroup G):Set G) ⊔ M = ⊤ := Q.normalizer_sup_eq_top' h
    rw [sup_of_le_left ((normal_subgroupOf_iff_le_normalizer h).mp ok)] at ht
    exact hQ (normalizer_eq_top_iff.mp ht)
  by_contra no
  have sub : M ≤ normalizer (Q:Set G) := by
    rw [← subgroupOf_eq_top]
    apply sylow_cover
    intro p hp R
    let P := (R : Subgroup M).map M.subtype
    have pr : P.Normal := by
      have r : P.subgroupOf M = (R:Subgroup M) := by
        apply Subgroup.map_injective M.subtype_injective
        exact Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_subtype_le _)
      have hpr : M ≤ normalizer (P:Set G) := by
        apply (normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le _)).mp
        rw [r]
        infer_instance
      have eq : normalizer (P:Set G) ⊔ M = ⊤ := R.normalizer_sup_eq_top
      rw [sup_of_le_left hpr] at eq
      exact normalizer_eq_top_iff.mp eq
    have ph : IsPGroup p P := R.isPGroup.map M.subtype
    change (R : Subgroup M) ≤ (normalizer (Q:Set G)).comap M.subtype
    apply Subgroup.map_le_iff_le_comap.mp
    change P ≤ normalizer (Q:Set G)
    by_cases pq : p = q
    · subst p
      exact (ph.le_sylow_of_normal Q).trans le_normalizer
    have he : (Q:Subgroup G) ≤ centralizer (P:Set G) := by
      by_contra k
      exact no ⟨p,q,hp.out,hq.out,P,Q,pq,ph,Q.isPGroup,by rw [normalizer_eq_top]; exact le_top,k⟩
    exact (show P ≤ centralizer (Q:Set G) from fun x hx y hy => (he hy x hx).symm).trans
      (centralizer_le_normalizer _)
  have lt : M < normalizer (Q:Set G) :=
    lt_of_le_of_ne sub (fun e => out (e.symm ▸ (show (Q:Subgroup G) ≤ normalizer (Q:Set G) from le_normalizer)))
  exact hQ (normalizer_eq_top_iff.mp (hm.lt_iff.mp lt))

private theorem action_pair (hn : ¬ Group.IsNilpotent G) : ActionPair G := by
  let := Fintype.ofFinite (Subgroup G)
  let s := Finset.univ.filter fun U : Subgroup G => ¬ Group.IsNilpotent U
  have mt : ¬ Group.IsNilpotent (⊤:Subgroup G) :=
    fun h => hn (Group.nilpotent_of_mulEquiv Subgroup.topEquiv)
  obtain ⟨L,hL,mn⟩ := Finset.exists_min_image s (fun U => Nat.card U)
    ⟨⊤,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mt⟩⟩
  have small (U : Subgroup L) (hu : U ≠ ⊤) : Group.IsNilpotent U := by
    let e := U.equivMapOfInjective L.subtype L.subtype_injective
    by_contra h
    have hh : ¬Group.IsNilpotent (U.map L.subtype) :=
      fun _ => h (Group.nilpotent_of_mulEquiv e.symm)
    have b := mn (U.map L.subtype) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have lt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hu)
    rw [Subgroup.card_top] at lt
    rw [Subgroup.card_map_of_injective L.subtype_injective] at b
    exact lt.not_ge b
  obtain ⟨p,q,hp,hq,P,Q,ne,pp,pq,hno,hc⟩ := minimal_action (Finset.mem_filter.mp hL).2 small
  refine ⟨p,q,hp,hq,P.map L.subtype,Q.map L.subtype,ne,pp.map _,pq.map _,?_,?_⟩
  · rintro _ ⟨g,hg,rfl⟩
    rw [mem_normalizer_iff]
    intro x
    have r := mem_normalizer_iff.mp (hno hg)
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨g*z*g⁻¹,(r z).mp hz,rfl⟩
    · rintro ⟨z,hz,he⟩
      refine ⟨g⁻¹*z*g,(r _).mpr (by rw [show g*(g⁻¹*z*g)*g⁻¹ = z by group]; exact hz),?_⟩
      change (g:G)⁻¹ * (z:G) * g = x
      change (z:G) = (g:G)*x*(g:G)⁻¹ at he
      rw [he]; group
  · intro h
    apply hc
    intro g hg x hx
    exact L.subtype_injective (h (Subgroup.mem_map_of_mem _ hg) _ (Subgroup.mem_map_of_mem _ hx))

/-- Choose a cyclic acting group minimal for a nontrivial coprime action. -/
theorem witness (h : ¬ Group.IsNilpotent G) :
    ∃ (p q : ℕ) (_ : p.Prime) (_ : q.Prime) (P Q : Subgroup G),
      p ≠ q ∧ IsPGroup p P ∧ IsPGroup q Q ∧ IsCyclic Q ∧
      Q ≤ normalizer P ∧ ¬ Q ≤ centralizer (P:Set G) ∧
      (∀ B < Q, B ≤ centralizer (P:Set G)) := by
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨p,q,hp,hq,P,S,ne,pp,pq,hn,hc⟩ := action_pair h
  let s := Finset.univ.filter (fun A : Subgroup G => A ≤ S ∧ ¬ A ≤ centralizer (P:Set G))
  obtain ⟨Q,hQ,mn⟩ := Finset.exists_min_image s (fun U => Nat.card U)
    ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,hc⟩⟩
  obtain ⟨qs,bad⟩ := (Finset.mem_filter.mp hQ).2
  have good : ∀ B < Q, B ≤ centralizer (P:Set G) := by
    intro B lt
    by_contra bg
    exact (Subgroup.card_lt_of_lt lt).not_ge
      (mn B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.le.trans qs,bg⟩))
  refine ⟨p,q,hp,hq,P,Q,ne,pp,pq.to_le qs,?_,qs.trans hn,bad,good⟩
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp bad
  have eq : zpowers x = Q := (zpowers_le.mpr hx).eq_or_lt.resolve_right
    (fun lt => hx' (good _ lt (mem_zpowers x)))
  rw [← eq]
  infer_instance
end Gap
