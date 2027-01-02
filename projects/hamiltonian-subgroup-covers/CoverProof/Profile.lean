module
public import CoverProof.Extend
public import CoverProof.Epis

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {C Q : Type*} [Group C] [Group Q] [Finite C] [Finite Q]

def homs (G Q : Type*) [Group G] [Group Q] [Finite G] [Finite Q] :
    Finset (G →* Q) := by
  let : Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (⇑f : G → Q))
    (fun _ _ h => DFunLike.coe_injective h)
  exact (Set.univ : Set (G →* Q)).toFinite.toFinset

@[simp] theorem mem_homs (f : G →* Q) : f ∈ homs G Q := by simp [homs]

def profile (G Q : Type*) [Group G] [Group Q] [Finite G] [Finite Q] (S : Subgroup Q) :=
  ((homs G Q).filter fun f => f.range = S).card

theorem profile_top : profile G Q ⊤ = Nat.card (epimorphisms G Q) := by
  let : Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (⇑f : G → Q))
    (fun _ _ h => DFunLike.coe_injective h)
  let := Fintype.ofFinite (G →* Q)
  unfold epimorphisms profile
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext f
  simp [MonoidHom.range_eq_top]

def entries (d : ℕ) (S : Subgroup Q) :=
  ((allSubs Q) ×ˢ ((Set.univ : Set Q).toFinite.toFinset)).filter fun p =>
    Accept d p.1 S p.2

@[simp] theorem mem_entries {d : ℕ} {S : Subgroup Q} {p : Subgroup Q × Q} :
    p ∈ entries d S ↔ Accept d p.1 S p.2 := by simp [entries]

def step (d : ℕ) (v : Subgroup Q → ℕ) (S : Subgroup Q) :=
  ∑ p ∈ entries d S, v p.1

theorem profile_cyclic [IsCyclic C] :
    profile (G × C) Q = step (Nat.card C) (profile G Q) := by
  obtain ⟨c,hc⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic C)
  rw [← orderOf_eq_card_of_zpowers_eq_top hc]
  funext S
  let A := (homs (G × C) Q).filter fun g => g.range = S
  let key (g : G × C →* Q) := ((left g).range,g (1,c))
  have hk : ∀ g ∈ A, key g ∈ entries (orderOf c) S := by
    intro g hg
    rw [mem_entries,← (mem_filter.mp hg).2]
    exact range_split hc g
  have part : profile (G × C) Q S =
      ∑ p ∈ entries (orderOf c) S, (A.filter fun g => key g = p).card := by
    simpa [profile,A] using partition _ _ key hk (fun _ => 1)
  rw [part]
  apply sum_congr rfl
  rintro ⟨R,x⟩ hp
  obtain ⟨hx,hr,he⟩ := mem_entries.mp hp
  change x^orderOf c = 1 at hx
  change ∀ a ∈ R, Commute a x at hr
  change R ⊔ Subgroup.zpowers x = S at he
  apply card_bij (fun g _ => left g)
  · intro g hg
    exact mem_filter.mpr ⟨mem_homs _,congrArg Prod.fst (mem_filter.mp hg).2⟩
  · intro g hg f hf h
    exact unique_ext hc h (congrArg Prod.snd ((mem_filter.mp hg).2.trans (mem_filter.mp hf).2.symm))
  · intro f hf
    have ef := (mem_filter.mp hf).2
    change f.range = R at ef
    obtain ⟨g,e1,e2⟩ := extend hc f x hx (by rw [ef]; exact hr)
    refine ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_homs _,?_⟩,?_⟩,e1⟩
    · have hh := (range_split hc g).2.2
      rw [e1,e2,ef] at hh
      exact hh.symm.trans he
    · simp [key,e1,e2,ef]

theorem profile_congr (e : G ≃* C) : profile G Q = profile C Q := by
  funext S
  refine card_bij' (fun f _ => f.comp e.symm.toMonoidHom) (fun f _ => f.comp e.toMonoidHom) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_filter,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.symm.surjective,Subgroup.map_top]
    exact ⟨mem_homs _,(mem_filter.mp hf).2⟩
  · intro f hf
    rw [mem_filter,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.surjective,Subgroup.map_top]
    exact ⟨mem_homs _,(mem_filter.mp hf).2⟩
  · intro f _
    ext x
    simp
  · intro f _
    ext x
    simp

end
end SubCovers
