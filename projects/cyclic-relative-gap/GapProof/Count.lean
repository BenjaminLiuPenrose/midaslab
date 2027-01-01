module

public import GapProof.Base

@[expose] public section

namespace Gap

open Subgroup
open scoped Pointwise Classical

variable {G : Type} [Group G]

def spread (M K : Subgroup G) : Set G :=
  {x | ∃ (g a : G), a ∈ M ∧ a ∉ K ∧ g*a*g⁻¹=x}

theorem spread_card [Finite G] (M K : Subgroup G) (hK : K ≤ M)
    (hi : ∀ (a : G), a ∈ M → a ∉ K → ∀ g : G, g*a*g⁻¹ ∈ M → g ∈ M) :
    M.index * (Nat.card M - Nat.card K) ≤ (spread M K).ncard := by
  let T : Set G := (M : Set G) \ (K : Set G)
  let f : (G ⧸ M) × T → spread M K := fun z =>
    ⟨z.1.out * z.2.val * z.1.out⁻¹, z.1.out, z.2, z.2.property.1, z.2.property.2, rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have e : x.out * a.val * x.out⁻¹ = y.out * b.val * y.out⁻¹ := congrArg Subtype.val h
    have he : (y.out⁻¹ * x.out) * a.val * (y.out⁻¹ * x.out)⁻¹ = b.val := by
      calc
        _ = y.out⁻¹ * (x.out * a.val * x.out⁻¹) * y.out := by group
        _ = _ := by rw [e]; group
    have k := hi a a.property.1 a.property.2 (y.out⁻¹*x.out) (he.symm ▸ b.property.1)
    have e' : y = x := by
      have hxy : (y.out : G ⧸ M) = (x.out : G ⧸ M) := QuotientGroup.eq.mpr k
      simpa only [Quotient.out_eq] using hxy
    subst y
    simp only [mul_right_cancel_iff, mul_left_cancel_iff] at e
    exact Prod.ext rfl (Subtype.ext e)
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, ← M.index_eq_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  have ht : T.ncard = Nat.card M - Nat.card K := by
    unfold T
    rw [Set.ncard_sdiff (show (K:Set G) ⊆ M from hK)]
    rfl
  rwa [ht] at h


theorem maximal_self {M : Subgroup G} (h : IsCoatom M) (hn : ¬ M.Normal) :
    normalizer (M:Set G) = M := by
  rcases (show M ≤ normalizer (M:Set G) from le_normalizer).eq_or_lt with e|lt
  · exact e.symm
  exact False.elim (hn (normalizer_eq_top_iff.mp (h.lt_iff.mp lt)))

variable [Finite G]

theorem spread_large (sep : ∀ U V : Subgroup G, IsCoatom U → IsCoatom V →
    U ≠ V → U ⊓ V = ⊥) {M : Subgroup G} (hM : IsCoatom M) (hn : ¬ M.Normal) :
    Nat.card G ≤ 2 * (spread M ⊥).ncard := by
  have f := spread_card M ⊥ bot_le (by
    intro a ha ha' g hg
    have e : M.map (MulAut.conj g).toMonoidHom = M := by
      by_contra h
      have hi : g*a*g⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom ⊓ M :=
        ⟨⟨a,ha,rfl⟩,hg⟩
      rw [sep (M.map (MulAut.conj g).toMonoidHom) M ((OrderIso.isCoatom_iff (MulAut.conj g).mapSubgroup M).mpr hM) hM h] at hi
      exact ha' (by simpa only [mem_bot, ← MulAut.conj_apply, map_eq_one_iff _ (MulAut.conj g).injective] using hi)
    have mem := (mem_normalizer_iff_map_conj_eq (H:=M) (g:=g)).mpr e
    rwa [maximal_self hM hn] at mem)
  have ne : M ≠ ⊥ := by rintro rfl; exact hn inferInstance
  have lt : 1 < Nat.card M := M.one_lt_card_iff_ne_bot.mpr ne
  rw [Subgroup.card_bot] at f
  calc
    _ = M.index * Nat.card M := M.index_mul_card.symm
    _ ≤ M.index * (2*(Nat.card M - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(M.index*(Nat.card M - 1)) := by ring
    _ ≤ _ := by gcongr

theorem not_separated (hne : Nontrivial G)
    (ha : ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal)
    (sep : ∀ U V : Subgroup G, IsCoatom U → IsCoatom V → U ≠ V → U ⊓ V = ⊥) :
    False := by
  obtain ⟨M,hM,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.index_eq_one.mp hM.1)
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  have hP : (P:Subgroup G) ≠ ⊤ := by
    intro h
    have i : IsPGroup p G := (show IsPGroup p ((⊤:Subgroup G)) by rw [← h]; exact P.isPGroup).of_equiv Subgroup.topEquiv
    have : Group.IsNilpotent G := i.isNilpotent
    exact ha M hM (Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM)
  obtain ⟨N,hN,hPN⟩ := (eq_top_or_exists_le_coatom _).resolve_left hP
  have dis : Disjoint (spread M ⊥) (spread N ⊥) := by
    rw [Set.disjoint_left]
    rintro _ ⟨g,a,ha,ha',rfl⟩ ⟨k,b,hb,hb',e⟩
    let f := MulAut.conj (k⁻¹ * g)
    have he : f a = b := by
      change k⁻¹*g*a*(k⁻¹*g)⁻¹ = b
      calc
        _ = k⁻¹ * (g*a*g⁻¹) * k := by group
        _ = _ := by rw [← e]; group
    have heq : M.map f.toMonoidHom = N := by
      by_contra h
      have hbi : b ∈ M.map f.toMonoidHom ⊓ N := ⟨⟨a,ha,he⟩,hb⟩
      rw [sep (M.map f.toMonoidHom) N ((OrderIso.isCoatom_iff f.mapSubgroup M).mpr hM) hN h] at hbi
      exact hb' hbi
    have heidx : N.index = M.index := by
      rw [← heq]; exact M.index_map_equiv f
    rw [← heidx] at hd
    exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hPN))
  have bound : (spread M ⊥ ∪ spread N ⊥).ncard < Nat.card G := by
    have nx (L : Subgroup G) : 1 ∉ spread L ⊥ := by
      rintro ⟨g,x,_,hx,h⟩
      exact hx (((MulAut.conj g).map_eq_one_iff).mp h)
    have s : (spread M ⊥ ∪ spread N ⊥) ⊂ Set.univ :=
      Set.ssubset_univ_iff.mpr (fun he => Or.elim (show 1 ∈ spread M ⊥ ∪ spread N ⊥ by rw [he]; trivial) (nx M) (nx N))
    simpa using Set.ncard_lt_ncard s
  rw [Set.ncard_union_eq dis] at bound
  have h1 := spread_large sep hM (ha _ hM)
  have h2 := spread_large sep hN (ha _ hN)
  omega
end Gap
