module

public import CsdProof.Classify
public import CsdProof.Cyclic

@[expose] public section

namespace Csd.Family

variable {p n : ℕ}
open scoped Pointwise

/-- The set products are equal. No normality assumption is made. -/
def perm {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)

theorem perm.symm {G : Type} [Group G] {H K : Subgroup G} (h : perm H K) : perm K H :=
  Eq.symm h

theorem perm_full (B : Subgroup (V n)) (H : Subgroup (W p n)) : perm (full B) H := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,w,hw,rfl⟩
    refine ⟨w,hw,w⁻¹ * v * w,?_,by group⟩
    change (w⁻¹ * v * w).a ∈ B
    simpa [mul_assoc, mul_comm, mul_left_comm] using (mem_full.mp hv)
  · rintro _ ⟨w,hw,v,hv,rfl⟩
    refine ⟨w * v * w⁻¹,?_,w,hw,by group⟩
    change (w * v * w⁻¹).a ∈ B
    simpa [mul_assoc, mul_comm, mul_left_comm] using (mem_full.mp hv)

theorem perm_graph (i : ZMod p) (B C : Subgroup (V n)) : perm (graph i B) (graph i C) := by
  have h (D E : Subgroup (V n)) : (graph i D : Set (W p n)) * (graph i E : Set (W p n)) ⊆
      (graph i E : Set (W p n)) * (graph i D : Set (W p n)) := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    refine ⟨lift i b,⟨b,hb,rfl⟩,lift i a,⟨a,ha,rfl⟩,?_⟩
    change lift i b * lift i a = lift i a * lift i b
    rw [← map_mul,← map_mul,mul_comm]
  exact Set.Subset.antisymm (h B C) (h C B)

theorem perm_inactive {B : Subgroup (V n)} (hb : ¬active B) (i : ZMod p) (C : Subgroup (V n)) :
    perm (graph 0 B) (graph i C) := by
  have he : graph 0 B = graph i B := by
    ext v
    rw [mem_graph,mem_graph]
    by_cases h : v.a ∈ B
    · have hn : ¬odd v.a := fun ho => hb ⟨v.a,h,ho⟩
      simp [hn]
    · simp [h]
  rw [he]
  exact perm_graph _ _ _

/-- Reverse products of even total parity have first coordinate zero or j - i.
A product of two odd lifts in the forward order has coordinate i - j. -/
theorem perm_active [Fact p.Prime] (hp : 2 < p) {B C : Subgroup (V n)} (hb : active B) (hc : active C) (i j : ZMod p) :
    perm (graph i B) (graph j C) ↔ i = j := by
  refine ⟨?_,fun e => e.symm ▸ perm_graph i B C⟩
  intro heq
  obtain ⟨a,ha,ho⟩ := hb
  obtain ⟨b,hb,hq⟩ := hc
  have h : lift i a * lift j b ∈ (graph i B : Set (W p n)) * (graph j C : Set (W p n)) :=
    ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  unfold perm at heq
  rw [heq] at h
  obtain ⟨_,⟨c,_,rfl⟩,_,⟨d,_,rfl⟩,e⟩ := h
  have ha' : c*d = a*b := congrArg W.a e
  have eqp : odd c ↔ odd d := by
    by_contra hne
    have hw := (odd_mul c d).mpr hne
    rw [ha', odd_mul] at hw
    exact hw (iff_of_true ho hq)
  have hx := congrArg W.x e
  by_cases hh : odd d
  · simp [mul_x,lift_x,eqp.mpr hh,hh,ho,hq] at hx
    have ht : (2 : ZMod p) ≠ 0 := by
      have hn : ¬ p ∣ 2 := fun h => (Nat.le_of_dvd (by decide) h).not_gt hp
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (2 : ZMod p) * (i-j) = 0 from by
      linear_combination -hx)).resolve_left ht
  · have hn := mt eqp.mp hh
    simp [mul_x,lift_x,hn,hh,ho,hq] at hx
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hx.symm)

theorem classify_perm [Fact p.Prime] (hp : 2 < p) (x y : Param p n) : compat x y ↔ perm (classify hp x) (classify hp y) := by
  change compat x y ↔ perm (decode x) (decode y)
  rcases x with B|B|⟨i,B⟩ <;> rcases y with C|C|⟨j,C⟩ <;>
    simp only [compat,decode,true_iff]
  · exact perm_full _ _
  · exact perm_full _ _
  · exact perm_full _ _
  · exact (perm_full _ _).symm
  · exact perm_graph _ _ _
  · exact perm_inactive B.property _ _
  · exact (perm_full _ _).symm
  · exact (perm_inactive C.property _ _).symm
  · exact (perm_active hp B.property C.property i j).symm

theorem classify_cyclic [Fact p.Prime] (hp : 2 < p) (x : Param p n) : ok x ↔ IsCyclic (classify hp x) := by
  change ok x ↔ IsCyclic (decode x)
  rcases x with B | B | ⟨i,B⟩
  · exact (full_cyclic hp B).symm
  · exact (graph_cyclic 0 B.val).symm
  · exact (graph_cyclic i B.val).symm

end Csd.Family
