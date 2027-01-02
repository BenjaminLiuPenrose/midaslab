module
public import CoverProof.Slice

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


def allSubs (G : Type*) [Group G] [Finite G] : Finset (Subgroup G) :=
  (Set.univ : Set (Subgroup G)).toFinite.toFinset

@[simp] theorem all_mem (H : Subgroup G) : H ∈ allSubs G := by simp [allSubs]

def pool (G : Type*) [Group G] [Finite G] (b : Prop) :=
  (allSubs G).filter fun H => H ≠ ⊤ ∧ (b ∨ H ≠ ⊥)

@[simp] theorem mem_pool (H : Subgroup G) (b : Prop) :
    H ∈ pool G b ↔ H ≠ ⊤ ∧ (b ∨ H ≠ ⊥) := by simp [pool]

def covers (U : Finset (Subgroup G)) (r : ℕ) :=
  (powersetCard r U).filter Covers

omit [Finite G] in
@[simp] theorem mem_covers {s U : Finset (Subgroup G)} {r : ℕ} :
    s ∈ covers U r ↔ s ⊆ U ∧ s.card = r ∧ Covers s := by
  simp [covers,and_assoc]

def low (r : ℕ) (s : Finset (Subgroup G)) := s.filter fun H => H.index ≤ r.factorial

omit [Finite G] in
theorem mem_low {s : Finset (Subgroup G)} {r : ℕ} {H : Subgroup G} :
    H ∈ low r s ↔ H ∈ s ∧ H.index ≤ r.factorial := mem_filter

omit [Finite G] in
theorem low_le (r : ℕ) (s : Finset (Subgroup G)) : low r s ⊆ s := filter_subset _ _

omit [Finite G] in
theorem partition {α : Type*} [DecidableEq α] (A : Finset α) {β : Type*}
    [DecidableEq β] (B : Finset β) (f : α → β) (h : ∀ a ∈ A, f a ∈ B) (w : β → ℕ) :
    ∑ a ∈ A, w (f a) = ∑ b ∈ B, (A.filter fun a => f a = b).card * w b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) h]
  refine sum_congr rfl fun b _ => ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

omit [Finite G] in
theorem split_any (U : Finset (Subgroup G)) (r : ℕ) (P : Subgroup G → Prop) [DecidablePred P]
    (good : ∀ s : Finset (Subgroup G), s.card = r → Covers s → Covers (s.filter P)) :
    (covers U r).card = ∑ j ∈ range (r+1), (covers (U.filter P) j).card *
      (U.card - (U.filter P).card).choose (r-j) := by
  let T := U.filter P
  let F := (T.powerset.filter fun s => s.card ≤ r ∧ Covers s)
  have hF {s} : s ∈ F ↔ s ⊆ T ∧ s.card ≤ r ∧ Covers s := by simp [F]
  have hlow : ∀ s ∈ covers U r, s.filter P ∈ F := by
    intro s hs
    obtain ⟨hu,he,hc⟩ := mem_covers.mp hs
    refine hF.mpr ⟨fun H hH => mem_filter.mpr ⟨hu (mem_filter.mp hH).1,(mem_filter.mp hH).2⟩,
      (card_le_card (filter_subset P s)).trans he.le,good s he hc⟩
  have fibre (t) (ht : t ∈ F) :
      ((covers U r).filter (fun s => s.filter P = t)).card =
        (U.card - T.card).choose (r-t.card) := by
    obtain ⟨htu,htr,htc⟩ := hF.mp ht
    rw [← card_sdiff_of_subset (show T ⊆ U from filter_subset P U),← card_powersetCard]
    symm
    apply card_bij' (fun u _ => t ∪ u) (fun s _ => s \ t)
    · intro u hu
      obtain ⟨hus,hue⟩ := mem_powersetCard.mp hu
      have hd : Disjoint t u := disjoint_left.mpr fun _ h1 h2 =>
        (mem_sdiff.mp (hus h2)).2 (htu h1)
      refine mem_filter.mpr ⟨mem_covers.mpr ⟨union_subset (htu.trans (filter_subset P U))
        (hus.trans sdiff_subset),?_,?_⟩,?_⟩
      · rw [card_union_of_disjoint hd,hue]; omega
      · intro x
        obtain ⟨H,hH,hx⟩ := htc x
        exact ⟨H,mem_union_left _ hH,hx⟩
      · ext H
        rw [mem_filter,mem_union]
        constructor
        · rintro ⟨h|h,hi⟩
          · exact h
          · obtain ⟨h1,h2⟩ := mem_sdiff.mp (hus h)
            exact (h2 (mem_filter.mpr ⟨h1,hi⟩)).elim
        · exact fun h => ⟨Or.inl h,(mem_filter.mp (htu h)).2⟩
    · intro s hs
      obtain ⟨hc,rfl⟩ := mem_filter.mp hs
      obtain ⟨hu,he,_⟩ := mem_covers.mp hc
      refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset (filter_subset P _),he]⟩
      intro H hH
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hH
      exact mem_sdiff.mpr ⟨hu h1,fun h => h2 (mem_filter.mpr ⟨h1,(mem_filter.mp h).2⟩)⟩
    · intro u hu
      have hs := (mem_powersetCard.mp hu).1
      ext H
      have hh : H ∈ u → H ∉ t := fun h h' => (mem_sdiff.mp (hs h)).2 (htu h')
      simp only [mem_sdiff,mem_union]
      tauto
    · intro s hs
      obtain ⟨_,rfl⟩ := mem_filter.mp hs
      exact union_sdiff_of_subset (filter_subset P _)
  have hf : ∀ s ∈ F, s.card ∈ range (r+1) := fun s hs =>
    mem_range.mpr (Nat.lt_succ_of_le (hF.mp hs).2.1)
  calc
    _ = ∑ t ∈ F, ((covers U r).filter (fun s => s.filter P = t)).card := by
      simpa using partition _ F (filter P) hlow (fun _ => 1)
    _ = ∑ t ∈ F, (U.card-T.card).choose (r-t.card) := sum_congr rfl fibre
    _ = _ := by
      rw [partition _ _ card hf (fun j => (U.card - T.card).choose (r-j))]
      refine sum_congr rfl fun j hj => ?_
      have ej : F.filter (fun s => s.card = j) = covers T j := by
        ext s
        rw [mem_filter,hF,mem_covers]
        have := mem_range.mp hj
        aesop
      rw [ej]

theorem split_size (U : Finset (Subgroup G)) (r : ℕ) :
    (covers U r).card = ∑ j ∈ range (r+1), (covers (low r U) j).card *
      (U.card - (low r U).card).choose (r-j) := by
  exact split_any U r (fun H => H.index ≤ r.factorial) (fun _ he => (cutoff he.le).mp)

end
end SubCovers
