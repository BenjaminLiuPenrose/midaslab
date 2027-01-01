module

public import DiamondProof.Bounds

@[expose] public section

/-!
# Sorting the three middle elements of a diamond

Both the common-bounds condition and its convex variant are invariant under
the two adjacent swaps. Sorting by the codes therefore loses no witnesses.
-/

namespace Diamonds
open scoped Classical

variable {L : Type*} [Lattice L]

theorem Good.swap₁ {want : Bool} {a b c : L} (h : Good want a b c) :
    Good want b a c := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩, hfull⟩ := h
  constructor
  · unfold Span
    rw [inf_comm b a, sup_comm b a]
    exact ⟨h₂,h₁,h₄,h₃⟩
  · intro hw w
    rw [inf_comm b a, sup_comm b a]
    specialize hfull hw w
    tauto

theorem Good.swap₂ {want : Bool} {a b c : L} (h : Good want a b c) :
    Good want a c b := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩, hfull⟩ := h
  constructor
  · unfold Span
    rw [inf_comm c b, sup_comm c b]
    exact ⟨h₁.symm,h₁.symm.trans h₂,h₃.symm,h₃.symm.trans h₄⟩
  · intro hw w
    rw [← h₁, ← h₃]
    specialize hfull hw w
    tauto

theorem sorted_iff (f : L ↪ ℕ) (s : Finset L) (want : Bool) :
    HasDiamond want s ↔ ∃ a b c, s = {a,b,c} ∧ f a < f b ∧ f b < f c ∧ Good want a b c := by
  constructor
  · rintro ⟨a,b,c,rfl,hab,hac,hbc,h⟩
    have ab := f.injective.ne hab
    have ac := f.injective.ne hac
    have bc := f.injective.ne hbc
    rcases lt_or_gt_of_ne ab with ab | ba
    · rcases lt_or_gt_of_ne bc with bc | cb
      · exact ⟨a,b,c,rfl,ab,bc,h⟩
      rcases lt_or_gt_of_ne ac with ac | ca
      · exact ⟨a,c,b,by ext; simp; tauto,ac,cb,h.swap₂⟩
      · exact ⟨c,a,b,by ext; simp; tauto,ca,ab,h.swap₂.swap₁⟩
    · rcases lt_or_gt_of_ne ac with ac | ca
      · exact ⟨b,a,c,by ext; simp; tauto,ba,ac,h.swap₁⟩
      rcases lt_or_gt_of_ne bc with bc | cb
      · exact ⟨b,c,a,by ext; simp; tauto,bc,ca,h.swap₁.swap₂⟩
      · exact ⟨c,b,a,by ext; simp; tauto,cb,ba,h.swap₁.swap₂.swap₁⟩
  · rintro ⟨a,b,c,rfl,hab,hbc,h⟩
    exact ⟨a,b,c,rfl,fun h' => hab.ne (congrArg f h'),
      fun h' => (hab.trans hbc).ne (congrArg f h'),
      fun h' => hbc.ne (congrArg f h'),h⟩

omit [Lattice L] in
/-- A strictly sorted enumeration is unique. -/
theorem sorted_unique (f : L ↪ ℕ) {a b c d e g : L}
    (hab : f a < f b) (hbc : f b < f c) (hde : f d < f e) (heg : f e < f g)
    (hs : ({a,b,c} : Finset L) = {d,e,g}) : a = d ∧ b = e ∧ c = g := by
  have key (w : L) : w = a ∨ w = b ∨ w = c ↔ w = d ∨ w = e ∨ w = g := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (show w ∈ ({a,b,c} : Finset L) ↔ w ∈ ({d,e,g} : Finset L) by rw [hs])
  have ad : a = d := by
    apply f.injective
    apply le_antisymm
    · rcases (key d).mpr (.inl rfl) with h|h|h
      · rw [h]
      · rw [h]; exact hab.le
      · rw [h]; exact (hab.trans hbc).le
    · rcases (key a).mp (.inl rfl) with h|h|h
      · rw [h]
      · rw [h]; exact hde.le
      · rw [h]; exact (hde.trans heg).le
  have cg : c = g := by
    apply f.injective
    apply le_antisymm
    · rcases (key c).mp (.inr (.inr rfl)) with h|h|h
      · rw [h]; exact (hde.trans heg).le
      · rw [h]; exact heg.le
      · rw [h]
    · rcases (key g).mpr (.inr (.inr rfl)) with h|h|h
      · rw [h]; exact (hab.trans hbc).le
      · rw [h]; exact hbc.le
      · rw [h]
  refine ⟨ad, ?_, cg⟩
  rcases (key b).mp (.inr (.inl rfl)) with h|h|h
  · exact False.elim (hab.ne (congrArg f (ad.trans h.symm)))
  · exact h
  · exact False.elim (hbc.ne (congrArg f (h.trans cg.symm)))

set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem strictA : masksA.Pairwise (· < ·) := by decide +kernel
theorem strictB : masksB.Pairwise (· < ·) := by decide +kernel

end Diamonds
