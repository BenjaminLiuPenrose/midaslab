module

public import ClassProof.Card
public import ClassProof.Base
public import ClassProof.Primary
public import ClassProof.Weights

@[expose] public section

/-!
# Relative subgroup commutativity degrees of finite nilpotent groups

A negative answer to Problem 2.7 of Lazorec and Tărnăuceanu (2019).
-/

namespace Rel

open scoped Pointwise Classical
open Finset

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
variable {p : ℕ} [Fact p.Prime]

/-- The bad subgroup X belongs to two P-invariant subgroups of consecutive orders
p^m and p^(m+1) in the Sylow subgroup P. -/
theorem consecutive (P : Sylow p G) (X : Subgroup G) (hx : X < (P : Subgroup G)) :
    ∃ (M : Subgroup G) (m : ℕ), X ≤ M ∧ M ≤ (P : Subgroup G) ∧
      (∀ g : (P : Subgroup G), ∀ x ∈ M, (g:G)*x*(g:G)⁻¹ ∈ M) ∧
      Nat.card M = p^m ∧ Nat.card (P : Subgroup G) = p^(m+1) := by
  let Q : Subgroup G := P
  have hproper : X.subgroupOf Q ≠ ⊤ := fun h => hx.not_ge (Subgroup.subgroupOf_eq_top.mp h)
  obtain ⟨L,hL,hXL⟩ := (eq_top_or_exists_le_coatom (X.subgroupOf Q)).resolve_left hproper
  have hn : L.Normal := Subgroup.NormalizerCondition.normal_of_coatom L
    Group.normalizerCondition_of_isNilpotent hL
  have hi : L.index = p := P.isPGroup.isCoatom_iff_index_eq_prime.mp hL
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp (P.isPGroup.to_subgroup L)
  refine ⟨L.map Q.subtype,m,?_,Subgroup.map_subtype_le L,?_,?_,?_⟩
  · exact fun x h => ⟨⟨x,hx.le h⟩,hXL (show (⟨x,hx.le h⟩ : Q) ∈ X.subgroupOf Q from h),rfl⟩
  · rintro g _ ⟨x,hx',rfl⟩
    exact ⟨g*x*g⁻¹,hn.conj_mem _ hx' g,rfl⟩
  · exact (Subgroup.card_map_of_injective Q.subtype_injective).trans hm
  · rw [pow_succ]
    exact L.card_mul_index.symm.trans (congrArg₂ Nat.mul hm hi)

/-- No finite nilpotent group has exactly two relative subgroup commutativity degrees. -/
theorem answer (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    (Set.range (sd (G:=G))).ncard ≠ 2 := by
  intro h
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨t,ht,⟨H,hH⟩,htwo⟩ := two_values h
  obtain ⟨A,_,B,hAB⟩ := (witness_iff H).mp (by rw [hH]; exact ht)
  obtain ⟨p,hp,Q,X,Y,hQ,hX,fail⟩ := primary A B hAB
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := hQ.exists_le_sylow
  obtain ⟨M,m,hXM,hMP,hi,hm,hn⟩ := consecutive P X (hX.trans_le hP)
  obtain ⟨w,hw,hz,hs⟩ := weights t ht htwo
  have dvd (N : Subgroup G) (hXN : X ≤ N) (hNP : N ≤ (P : Subgroup G))
      (hin : ∀ g : (P : Subgroup G), ∀ x ∈ N, (g:G)*x*(g:G)⁻¹ ∈ N) :
      p ∣ Nat.card (Subgroup N) := by
    have hN := (witness_iff N).mpr ⟨X,hXN,Y,fail⟩
    have ho : (p:ℤ) ∣ ∑ Z ∈ below N, w Z :=
      orbit_zero P N P.isPGroup hNP hin w hw
        (fun Z hZ ha => hz Z (fixed_normal P Z hZ ha))
    rw [hs N hN] at ho
    exact_mod_cast ho
  have dm := dvd M hXM hMP hi
  have dn := dvd P (hXM.trans hMP) le_rfl (fun g x hx =>
    (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem g.property hx)
      ((P : Subgroup G).inv_mem g.property))
  have a : p ∣ m+1 := Nat.modEq_zero_iff_dvd.mp
    ((lattice_card M hm).symm.trans (Nat.modEq_zero_iff_dvd.mpr dm))
  have b : p ∣ m+1+1 := Nat.modEq_zero_iff_dvd.mp
    ((lattice_card (P : Subgroup G) hn).symm.trans (Nat.modEq_zero_iff_dvd.mpr dn))
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right a).mpr b)

/-- In particular, no finite p-group has exactly two relative degrees. -/
theorem pgroup_answer (G : Type) [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (h : IsPGroup p G) :
    (Set.range (sd (G:=G))).ncard ≠ 2 := by
  have : Group.IsNilpotent G := h.isNilpotent
  exact answer G

/-- If some pair fails to permute, a proper subgroup gives a third value,
different from both one and the degree of the whole group. -/
theorem third_value (G : Type) [Group G] [Finite G] [Group.IsNilpotent G]
    (A B : Subgroup G) (hf : (A : Set G) * (B : Set G) ≠ (B : Set G) * (A : Set G)) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ sd H ≠ 1 ∧ sd H ≠ sd (⊤ : Subgroup G) := by
  let := Fintype.ofFinite (Subgroup G)
  have ne : sd (⊤ : Subgroup G) ≠ 1 :=
    (witness_iff ⊤).mpr ⟨A,le_top,B,hf⟩
  have hb : sd (⊥ : Subgroup G) = 1 := by
    by_contra he
    obtain ⟨X,hX,Y,hY⟩ := (witness_iff ⊥).mp he
    have hx := le_bot_iff.mp hX
    subst X
    exact hY (Subgroup.set_mul_normal_comm _ _).symm
  by_contra! hn
  apply answer G
  refine Set.ncard_eq_two.mpr ⟨1,sd (⊤ : Subgroup G),ne.symm,?_⟩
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

end Rel
