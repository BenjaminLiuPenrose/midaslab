module
public import MinimalProof.Roots

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}
theorem power_nat {z a : G} (h : a ∈ zpowers z) : ∃ k : ℕ, z^k = a := by
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp h
  have hn : 0 ≤ i % (orderOf z : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast (orderOf_pos z).ne')
  exact ⟨(i % (orderOf z : ℤ)).toNat,by rw [← zpow_natCast,Int.toNat_of_nonneg hn,zpow_mod_orderOf]⟩

def Pair (x y : G) : Prop := ∀ L : Subgroup G, x ∈ L → y ∈ L → L = ⊤

omit [Finite G] in
theorem Pair.flip (h : Pair x y) : Pair y x := fun M u v => h M v u

theorem norm (hg : IsPGroup p G) (ha : IsCoatom A) : A.Normal := by
  have := hg.isNilpotent
  exact Group.normalizerCondition_of_isNilpotent.normal_of_coatom A ha

theorem idx (hg : IsPGroup p G) (ha : IsCoatom A) : A.index = p := by
  have := hg.isNilpotent
  exact hg.isCoatom_iff_index_eq_prime.mp ha

omit [Finite G] in
theorem avoid (gen : Pair x y) (ha : IsCoatom A) (hx : x ∈ A) : y ∉ A :=
  fun hy => ha.1 (gen _ hx hy)

/-- A member of a generating pair lies in just one maximal subgroup. -/
theorem only_max (hg : IsPGroup p G) (gen : Pair x y) (ha : IsCoatom A)
    (hb : IsCoatom B) (hx : x ∈ A) (hx' : x ∈ B) : A ≤ B := by
  have na := norm hg ha
  have nb := norm hg hb
  have eq : zpowers y ⊔ (A ⊓ B) = ⊤ :=
    gen _ (mem_sup_right (show x ∈ A ⊓ B from ⟨hx,hx'⟩)) (mem_sup_left (mem_zpowers _))
  intro z hz
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_sup_of_normal_right.mp
    (show z ∈ zpowers y ⊔ (A ⊓ B) by rw [eq]; trivial)
  obtain ⟨k,rfl⟩ := power_nat ha'
  have he := power_mem hp.out A (idx hg ha) (avoid gen ha hx) ((A.mul_mem_cancel_right hb'.1).mp hz)
  obtain ⟨m,rfl⟩ := he
  rw [pow_mul]
  exact B.mul_mem (B.pow_mem ((idx hg hb) ▸ B.pow_index_mem y) _) hb'.2

theorem swap (hg : IsPGroup p G) (gen : Pair x y) (ha : IsCoatom A) (hx : x ∈ A)
    {z : G} (hz : z ∉ A) : Pair x z := by
  intro L hl hzl
  rcases eq_top_or_exists_le_coatom L with e|⟨M,hm,h⟩
  · exact e
  · exact (hz (only_max hg gen hm ha (h hl) hx (h hzl))).elim

end LCMBound
end
