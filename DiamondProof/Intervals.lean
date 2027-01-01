module

public import DiamondProof.Counterexample

@[expose] public section

/-!
# Counting actual five-element sets

Each five-element sublattice is counted once via its three middle elements.
The proof works in every lattice. For the convex variant we require every
element of the interval, including both endpoints, to belong to the set.
-/
namespace Diamonds
open scoped Classical
variable {L : Type*} [Lattice L]

/-- A five-element diamond sublattice. With convexity required it is the entire interval. -/
def Five (convex : Bool) (t : Finset L) : Prop :=
  t.card = 5 ∧ ∃ (l u : L) (s : Finset L),
    t = insert l (insert u s) ∧ s.card = 3 ∧
    (∀ x ∈ s, l < x ∧ x < u) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ⊓ y = l ∧ x ⊔ y = u) ∧
    (convex = true → ∀ w, l ≤ w → w ≤ u → w ∈ t)

noncomputable def middle (t : Finset L) : Finset L :=
  t.filter (fun x => (∃ y ∈ t, y < x) ∧ ∃ z ∈ t, x < z)

private lemma recover {t s : Finset L} {l u : L} (h : t = insert l (insert u s))
    (hs : s.card = 3) (hp : ∀ x ∈ s, l < x ∧ x < u) : middle t = s := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hlu := (hp a ha).1.trans (hp a ha).2
  subst t
  ext x
  simp only [middle, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hx, ⟨y,hy,hyx⟩, ⟨z,hz,hxz⟩⟩
    rcases hx with rfl|rfl|hx
    · rcases hy with rfl|rfl|hy
      · exact (lt_irrefl _ hyx).elim
      · exact (lt_asymm hlu hyx).elim
      · exact (lt_asymm (hp _ hy).1 hyx).elim
    · rcases hz with rfl|rfl|hz
      · exact (lt_asymm hlu hxz).elim
      · exact (lt_irrefl _ hxz).elim
      · exact (lt_asymm (hp _ hz).2 hxz).elim
    · exact hx
  · intro hx
    exact ⟨.inr (.inr hx), ⟨l,.inl rfl,(hp x hx).1⟩, u,.inr (.inl rfl),(hp x hx).2⟩

private lemma genuine {a b c : L} (hn : b ≠ c) (h : Span a b c) :
    a ⊓ b < a ∧ a < a ⊔ b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  constructor
  · apply inf_lt_left.mpr
    intro hab
    have hac : a ≤ c := inf_eq_left.mp (h₁.symm.trans (inf_eq_left.mpr hab))
    exact hn ((sup_eq_right.mpr hab).symm.trans (h₃.trans (sup_eq_right.mpr hac)))
  · apply lt_of_le_of_ne le_sup_left
    intro ha
    have hba : b ≤ a := sup_eq_left.mp ha.symm
    have hca : c ≤ a := sup_eq_left.mp (h₃.symm.trans ha.symm)
    exact hn ((inf_eq_right.mpr hba).symm.trans (h₁.trans (inf_eq_right.mpr hca)))

private lemma from_three {want : Bool} {s : Finset L} (hs : HasDiamond want s) :
    ∃ t, Five want t ∧ middle t = s := by
  obtain ⟨a,b,c,rfl,hab,hac,hbc,sp,hfull⟩ := hs
  let l := a ⊓ b
  let u := a ⊔ b
  let m : Finset L := {a,b,c}
  have hc : m.card = 3 := Finset.card_eq_three.mpr ⟨_,_,_,hab,hac,hbc,rfl⟩
  have ha : l < a ∧ a < u := genuine hbc sp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sp
  have hb : l < b ∧ b < u := by
    rw [show l = b ⊓ a from inf_comm _ _, show u = b ⊔ a from sup_comm _ _]
    exact genuine hac ⟨(inf_comm _ _).trans h₂,(inf_comm _ _).trans h₁,
      (sup_comm _ _).trans h₄,(sup_comm _ _).trans h₃⟩
  have hz : l < c ∧ c < u := by
    rw [show l = c ⊓ a from h₁.trans (inf_comm _ _), show u = c ⊔ a from h₃.trans (sup_comm _ _)]
    exact genuine hab ⟨((inf_comm _ _).trans h₁.symm).trans (h₂.trans (inf_comm _ _)),
      (inf_comm _ _).trans h₁.symm, ((sup_comm _ _).trans h₃.symm).trans (h₄.trans (sup_comm _ _)),
      (sup_comm _ _).trans h₃.symm⟩
  have hp : ∀ x ∈ m, l < x ∧ x < u := by simp [m,ha,hb,hz]
  refine ⟨insert l (insert u m), ⟨?_,l,u,m,rfl,hc,hp,?_,?_⟩,recover rfl hc hp⟩
  · have hu : u ∉ m := fun h => lt_irrefl _ (hp _ h).2
    have hl : l ∉ insert u m := by
      simp only [Finset.mem_insert]
      exact not_or.mpr ⟨(ha.1.trans ha.2).ne, fun h => lt_irrefl _ (hp _ h).1⟩
    rw [Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hu, hc]
  · simp only [m, Finset.mem_insert, Finset.mem_singleton, l, u]
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) h <;>
      first | exact (h rfl).elim | exact ⟨rfl,rfl⟩ | exact ⟨h₁.symm,h₃.symm⟩ |
        exact ⟨h₂.symm,h₄.symm⟩ | rw [inf_comm, sup_comm]; grind
  · intro hw w hw₁ hw₂
    simpa only [Finset.mem_insert, m, Finset.mem_singleton] using hfull hw w hw₁ hw₂

private theorem middle_bij (L : Type*) [Lattice L] (want : Bool) :
    Set.BijOn middle {t : Finset L | Five want t} {s : Finset L | HasDiamond want s} := by
  refine ⟨?_,?_,fun _ hs => from_three hs⟩
  · rintro t ⟨_,l,u,s,ht,hc,hp,hpairs,hfill⟩
    change HasDiamond want (middle t)
    rw [recover ht hc hp]
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
    obtain ⟨hab₁,hab₂⟩ := hpairs a (by simp) b (by simp) hab
    obtain ⟨hac₁,hac₂⟩ := hpairs a (by simp) c (by simp) hac
    obtain ⟨hbc₁,hbc₂⟩ := hpairs b (by simp) c (by simp) hbc
    refine ⟨a,b,c,rfl,hab,hac,hbc,⟨hab₁.trans hac₁.symm,hab₁.trans hbc₁.symm,
      hab₂.trans hac₂.symm,hab₂.trans hbc₂.symm⟩,?_⟩
    intro hw w hw₁ hw₂
    rw [hab₁] at hw₁
    rw [hab₂] at hw₂
    rw [hab₁,hab₂]
    simpa only [ht, Finset.mem_insert, Finset.mem_singleton] using hfill hw w hw₁ hw₂
  · rintro t ⟨_,l,u,s,ht,hc,hp,hpairs,_⟩ t' ⟨_,l',u',s',ht',hc',hp',hpairs',_⟩ he
    rw [recover ht hc hp, recover ht' hc' hp'] at he
    subst s'
    obtain ⟨a,b,c,hab,_,_,rfl⟩ := Finset.card_eq_three.mp hc
    obtain ⟨h₁,h₂⟩ := hpairs a (by simp) b (by simp) hab
    obtain ⟨h₁',h₂'⟩ := hpairs' a (by simp) b (by simp) hab
    rw [ht,ht',← h₁,← h₁',← h₂,← h₂']

theorem five_count (L : Type*) [Lattice L] (want : Bool) :
    Nat.card {t : Finset L // Five want t} = number L want :=
  Nat.card_congr (middle_bij L want).equiv

/-- Four counts as cardinalities of sets of five actual subgroups. -/
theorem five_totals :
    Nat.card {t : Finset (AddSubgroup (ZMod 4 × ZMod 4 × ZMod 4)) // Five false t} = 861 ∧
    Nat.card {t : Finset (AddSubgroup (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2)) // Five false t} = 2177 ∧
    Nat.card {t : Finset (AddSubgroup (ZMod 4 × ZMod 4 × ZMod 4)) // Five true t} = 189 ∧
    Nat.card {t : Finset (AddSubgroup (ZMod 8 × ZMod 2 × ZMod 2 × ZMod 2)) // Five true t} = 497 := by
  simp only [five_count]
  exact ⟨countA.1,countB.1,countA.2,countB.2⟩

end Diamonds
