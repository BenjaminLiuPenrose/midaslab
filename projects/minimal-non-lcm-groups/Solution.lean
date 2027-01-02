module
public import MinimalProof.Elements

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

/-- Lazorec, Question 2.5. Minimality is with respect to proper subgroups. -/
theorem characterization {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hg : IsPGroup p G) : Minimal G ↔ ∃ k : ℕ, 0 < k ∧ Pattern p G k := by
  constructor
  · intro hm
    obtain ⟨k,h⟩ := forward hg hm
    exact ⟨k,height_pos hg h,h⟩
  · rintro ⟨_,_,h⟩
    exact converse hg h

theorem unique_height {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hg : IsPGroup p G) {k l : ℕ} (hk : Pattern p G k) (hl : Pattern p G l) : k = l := by
  obtain ⟨_,x,hx,he⟩ := core_height hg hk
  obtain ⟨_,y,hy,hf⟩ := core_height hg hl
  have h1 := orderOf_dvd_iff_pow_eq_one.mpr (hl.bound x hx)
  have h2 := orderOf_dvd_iff_pow_eq_one.mpr (hk.bound y hy)
  rw [he,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at h1
  rw [hf,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at h2
  exact le_antisymm h1 h2

end LCMBound
end
