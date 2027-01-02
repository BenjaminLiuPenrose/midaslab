module
public import CoverProof.Split

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {Q : Type*} [Group Q] [Finite Q]

def joint (s : Finset (Subgroup G)) : Subgroup G := ⨅ H : s, H.val

omit [Finite G] in
theorem mem_joint {s : Finset (Subgroup G)} {x : G} :
    x ∈ joint s ↔ ∀ H ∈ s, x ∈ H := by
  simp [joint,Subgroup.mem_iInf]

omit [Finite G] in
theorem joint_bound {s : Finset (Subgroup G)} {r j : ℕ} {U : Finset (Subgroup G)}
    (hs : s ∈ covers (low r U) j) : (joint s).index ≤ r.factorial^j := by
  obtain ⟨ht,he,_⟩ := mem_covers.mp hs
  apply (Subgroup.index_iInf_le (fun H : s => H.val)).trans
  calc
    _ ≤ ∏ _ : s, r.factorial := prod_le_prod fun H _ => (mem_low.mp (ht H.property)).2
    _ = _ := by simp [he]

def pull (f : G →* Q) (s : Finset (Subgroup Q)) := s.image (Subgroup.comap f)

variable (f : G →* Q) (hf : Function.Surjective f)

omit [Finite G] [Finite Q] in
theorem pull_joint (s : Finset (Subgroup Q)) :
    joint (pull f s) = Subgroup.comap f (joint s) := by
  ext x
  simp [mem_joint,pull,Subgroup.mem_comap]

include hf
omit [Finite G] [Finite Q] in
theorem pull_joint_iff (s : Finset (Subgroup Q)) :
    joint (pull f s) = f.ker ↔ joint s = ⊥ := by
  rw [pull_joint]
  exact (Subgroup.comap_injective hf).eq_iff (a := joint s) (b := ⊥)

omit [Finite G] [Finite Q] in
theorem pull_covers (s : Finset (Subgroup Q)) : Covers (pull f s) ↔ Covers s := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨H,hH,hx⟩ := h x
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hH
    exact ⟨U,hU,hx⟩
  · intro h x
    obtain ⟨U,hU,hx⟩ := h (f x)
    exact ⟨_,mem_image.mpr ⟨U,hU,rfl⟩,hx⟩

theorem pull_pool (b : Prop) (H : Subgroup Q) :
    H.comap f ∈ pool G b ↔ H ∈ pool Q (b ∨ f.ker ≠ ⊥) := by
  rw [mem_pool,mem_pool]
  have ht : H.comap f = ⊤ ↔ H = ⊤ := by
    rw [← Subgroup.comap_top f]
    exact (Subgroup.comap_injective hf).eq_iff
  have he : H.comap f = ⊥ ↔ f.ker = ⊥ ∧ H = ⊥ := by
    constructor
    · intro h
      have hk : f.ker = ⊥ := by
        apply le_bot_iff.mp
        rw [← h]
        intro x hx
        change f x ∈ H
        rw [MonoidHom.mem_ker.mp hx]
        exact H.one_mem
      exact ⟨hk,Subgroup.comap_injective hf (show H.comap f = f.ker from h.trans hk.symm)⟩
    · rintro ⟨hk,rfl⟩
      exact hk
  simp only [ne_eq,ht,he]
  tauto

theorem pull_iff (r j : ℕ) (b : Prop) (s : Finset (Subgroup Q)) :
    pull f s ∈ covers (low r (pool G b)) j ↔
      s ∈ covers (low r (pool Q (b ∨ f.ker ≠ ⊥))) j := by
  rw [mem_covers,mem_covers,pull_covers f hf]
  have hc : (pull f s).card = s.card := card_image_of_injective _ (Subgroup.comap_injective hf)
  rw [hc]
  have e (H : Subgroup Q) : H.comap f ∈ low r (pool G b) ↔
      H ∈ low r (pool Q (b ∨ f.ker ≠ ⊥)) := by
    rw [mem_low,mem_low,pull_pool f hf,Subgroup.index_comap_of_surjective _ hf]
  simp only [pull,Finset.image_subset_iff]
  simp only [Finset.subset_iff,e]

omit [Finite G] [Finite Q] in
theorem push_pull (s : Finset (Subgroup Q)) : (pull f s).image (Subgroup.map f) = s := by
  rw [pull,image_image]
  simp [Function.comp_def,Subgroup.map_comap_eq_self_of_surjective hf]

omit hf [Finite G] [Finite Q] in
theorem pull_push (s : Finset (Subgroup G)) (h : joint s = f.ker) :
    pull f (s.image (Subgroup.map f)) = s := by
  rw [pull,image_image]
  have e (H : Subgroup G) (hH : H ∈ s) : (H.map f).comap f = H :=
    Subgroup.comap_map_eq_self (by
      rw [← h]
      exact fun _ hx => mem_joint.mp hx H hH)
  exact (image_congr (g := id) (fun H hH => e H hH)).trans image_id

end
end SubCovers
