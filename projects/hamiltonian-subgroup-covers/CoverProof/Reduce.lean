module
public import CoverProof.Quotients
public import CoverProof.Cap

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {Q : Type*} [Group Q] [Finite Q]

omit [Finite G] in
theorem select_forced (hn : ∀ H : Subgroup G, H.Normal) (r : ℕ)
    {s : Finset (Subgroup G)} (h : s.card ≤ r) (hc : Covers s)
    {N : Subgroup G} (hle : N ≤ forced G r) :
    Covers (s.filter fun H => N ≤ H) := by
  let T := s.powerset.filter Covers
  have hs : s ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩
  obtain ⟨t,ht,hm⟩ := T.exists_min_image card ⟨s,hs⟩
  obtain ⟨hst,htc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hst
  intro x
  obtain ⟨H,hH,hx⟩ := htc x
  refine ⟨H,mem_filter.mpr ⟨sub hH,hle.trans ?_⟩,hx⟩
  have bad : ¬ Covers (t.erase H) := by
    intro he
    have ht' : t.erase H ∈ T :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),he⟩
    exact (not_lt_of_ge (hm _ ht')) (card_erase_lt_of_mem hH)
  unfold Covers at bad
  push Not at bad
  obtain ⟨y,hy⟩ := bad
  have priv (R) (hR : R ∈ t) (h' : y ∈ R) : R = H := by
    by_contra ne
    exact hy R (mem_erase.mpr ⟨ne,hR⟩) h'
  obtain ⟨R,hR,h'⟩ := htc y
  exact essential hn htc hH (show y ∈ H by rwa [← priv R hR h']) priv ((card_le_card sub).trans h)

variable (f : G →* Q) (hf : Function.Surjective f)
include hf
theorem above (b : Prop) :
    (pool G b).filter (fun H => f.ker ≤ H) = pull f (pool Q (b ∨ f.ker ≠ ⊥)) := by
  ext H
  rw [mem_filter,pull,mem_image]
  constructor
  · rintro ⟨hH,hk⟩
    have he := Subgroup.comap_map_eq_self hk
    exact ⟨H.map f,(pull_pool f hf b _).mp (by rwa [he]),he⟩
  · rintro ⟨U,hU,rfl⟩
    refine ⟨(pull_pool f hf b _).mpr hU,?_⟩
    intro x hx
    rw [Subgroup.mem_comap,MonoidHom.mem_ker.mp hx]
    exact U.one_mem

omit [Finite G] [Finite Q] in
theorem pull_count (t : Finset (Subgroup Q)) :
    (pull f t).card = t.card := card_image_of_injective _ (Subgroup.comap_injective hf)

omit [Finite G] [Finite Q] in
theorem pull_total (T : Finset (Subgroup Q)) (j : ℕ) :
    (covers (pull f T) j).card = (covers T j).card := by
  symm
  apply card_bij (fun s _ => pull f s)
  · intro s hs
    rw [mem_covers,pull_count f hf,pull_covers f hf]
    obtain ⟨hsub,he,hc⟩ := mem_covers.mp hs
    exact ⟨image_subset_image hsub,he,hc⟩
  · intro s _ t _ he
    exact Function.LeftInverse.injective (push_pull f hf) he
  · intro t ht
    obtain ⟨hsub,he,hc⟩ := mem_covers.mp ht
    let s := t.image (Subgroup.map f)
    have hs : s ⊆ T := by
      have hl := image_subset_image (f := Subgroup.map f) hsub
      rwa [push_pull f hf] at hl
    have eq : pull f s = t := by
      unfold pull s
      rw [image_image]
      apply Eq.trans _ image_id
      apply image_congr
      intro H hH
      obtain ⟨R,_,rfl⟩ := mem_image.mp (hsub hH)
      simp [Subgroup.map_comap_eq_self_of_surjective hf]
    refine ⟨s,mem_covers.mpr ⟨hs,?_,?_⟩,eq⟩
    · rw [← pull_count f hf s,eq,he]
    · rwa [← pull_covers f hf,eq]

theorem reduction (hn : ∀ H : Subgroup G, H.Normal) (r : ℕ)
    (hk : f.ker ≤ forced G r) (b : Prop) :
    number G b r =
      ∑ j ∈ range (r+1), number Q (b ∨ f.ker ≠ ⊥) j *
        ((pool G b).card - (pool Q (b ∨ f.ker ≠ ⊥)).card).choose (r-j) := by
  rw [number,split_any _ r (fun H => f.ker ≤ H) (fun _ h hc => select_forced hn _ h.le hc hk)]
  simp only [above f hf,pull_count f hf,pull_total f hf,number]

end
end SubCovers
