module

public import GapProof.CrossOrbit

@[expose] public section

namespace Gap.Cross

open Subgroup Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    {p q : ℕ} [primeP : Fact p.Prime] [primeQ : Fact q.Prime]
    {P Q B : Subgroup G} {w : Subgroup G → ℚ}

omit [Finite G] in
theorem cyc_mono {A C : Subgroup G} (h : A ≤ C) : cyc A ⊆ cyc C := by
  intro X hx
  obtain ⟨hx,hc⟩ := mem_cyc.mp hx
  exact mem_cyc.mpr ⟨hx.trans h,hc⟩

omit [Finite G] in
theorem cyc_pos (B : Subgroup G) : (0:ℚ) < (cyc B).card := by
  have h : 0 < (cyc B).card := card_pos.mpr ⟨⊥,mem_cyc.mpr ⟨bot_le,inferInstance⟩⟩
  exact_mod_cast h

/-- Three distinct conjugates already force a lower bound on the weight
deficit inside the kernel of the last quotient of order q. -/
theorem lower (hw : Rules w) (hne : p ≠ q) (hp : IsPGroup p P) (hq : IsPGroup q Q)
    (cq : IsCyclic Q) (hn : Q ≤ normalizer P) (act : ¬ Q ≤ centralizer (P : Set G))
    (bl : B < Q) (bm : ∀ X < Q, X ≤ B) :
    (3:ℚ) * (cyc B).card ≤ D w (P ⊔ B) := by
  have co := IsPGroup.coprime_card_of_ne _ _ hne P Q hp hq
  have he := card_join hn co
  obtain ⟨Y,Z,hy,hz,qy,qz,yz⟩ := triple hw co cq hn act
  have hl {C : Subgroup G} (le : C ≤ P ⊔ Q) := bad_large he co le_sup_right cq hy.le hy.cyclic hy.card qy le
  have bq : ¬ Good Q := hl le_sup_right cq (dvd_refl _)
  have ht : D w (P ⊔ Q) = 0 := hw.total _ (fun h => bq (h _ le_sup_right cq))
  have heq : cyc Q = insert Q (cyc B) := by
    ext X
    simp only [mem_cyc,mem_insert]
    refine ⟨fun h => ?_,?_⟩
    · rcases lt_or_eq_of_le h.1 with e|e
      · exact Or.inr ⟨bm X e,h.2⟩
      · exact Or.inl e
    · rintro (rfl|⟨h,h'⟩)
      · exact ⟨le_rfl,cq⟩
      · exact ⟨h.trans bl.le,h'⟩
  have qw : w Q = (cyc B).card + (1:ℚ) := by
    rw [hw.maximal hq cq bq, heq, card_insert_of_notMem, Nat.cast_add, Nat.cast_one]
    exact fun h => bl.not_ge (mem_cyc.mp h).1
  have outside {X : Subgroup G} (xl : X ≤ P ⊔ Q) (xc : IsCyclic X) (xe : Nat.card X = Nat.card Q) :
      X ∈ cyc (P ⊔ Q) \ cyc (P ⊔ B) := by
    refine mem_sdiff.mpr ⟨mem_cyc.mpr ⟨xl,xc⟩,fun h => ?_⟩
    have d := card_dvd_of_le (mem_cyc.mp h).1
    rw [xe,card_join (bl.le.trans hn) (co.of_dvd_right (card_dvd_of_le bl.le))] at d
    exact (card_lt_of_lt bl).not_ge (Nat.le_of_dvd Nat.card_pos (co.symm.dvd_of_dvd_mul_left d))
  have incl : ({Q,Y,Z} : Finset (Subgroup G)) ⊆ cyc (P ⊔ Q) \ cyc (P ⊔ B) := by
    intro X hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact outside le_sup_right cq rfl
    · exact outside hy.le hy.cyclic hy.card
    · exact outside hz.le hz.cyclic hz.card
  have nonpos : ∀ X ∈ cyc (P ⊔ Q) \ cyc (P ⊔ B), X ∉ ({Q,Y,Z} : Finset (Subgroup G)) →
      1 - w X ≤ 0 := by
    intro X hx _
    obtain ⟨inH,out⟩ := mem_sdiff.mp hx
    obtain ⟨xl,xc⟩ := mem_cyc.mp inH
    have xm := projects hn co bm xl (fun a => out (mem_cyc.mpr ⟨a,xc⟩))
    obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp hp
    obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp hq
    have xd := card_dvd_of_le xl
    rw [he,hi,hj] at xd
    exact sub_nonpos.mpr (weight_ge hw xc (hl xl xc xm) primeP.out primeQ.out xd)
  have bound := sum_le_sum_of_subset_of_nonpos incl nonpos
  have sub : cyc (P ⊔ B) ⊆ cyc (P ⊔ Q) := cyc_mono (sup_le_sup_left bl.le _)
  rw [sum_sdiff_eq_sub sub] at bound
  change D w (P ⊔ Q) - D w (P ⊔ B) ≤ _ at bound
  rw [ht,sum_insert (by simp [qy,qz]),sum_insert (by simp [yz]),sum_singleton,
    hy.weight,hz.weight,qw] at bound
  linarith

end Gap.Cross
