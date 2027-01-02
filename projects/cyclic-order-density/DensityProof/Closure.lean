module
public import DensityProof.Stability

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

variable {n : ℕ}

theorem weight_range (k : ℕ) : weight k ∈ Set.Icc (0 : ℝ) 1 := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simp [weight]
  exact ⟨by unfold weight; positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hk)⟩

theorem hit_range (n k : ℕ) : hit n k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit
  split
  · exact weight_range _
  · simp

theorem weight_pos (hn : 0 < n) : 0 < weight n :=
  inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hn)

variable (G : Type) [Group G] [Fintype G]

theorem mass_pos (hn : 0 < n) : 0 < mass n G weight := by
  exact sum_pos' (fun _ _ => (weight_range _).1)
    ⟨1,mem_univ _,by simpa using weight_pos hn⟩

theorem hit_pos (hn : 0 < n) : 0 < mass n G (hit n) := by
  exact sum_pos' (fun _ _ => (hit_range _ _).1)
    ⟨1,mem_univ _,by simpa [hit] using weight_pos hn⟩

def score (n : ℕ) (G : Type) [Group G] [Fintype G] : ℝ :=
  mass n G weight / mass n G (hit n)

theorem stable (hn : 0 < n) : 1 / score n G ∈ closure (values n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let C := Multiplicative (ZMod n)
  have hc : Fintype.card C = n := by
    rw [Fintype.card_congr (Multiplicative.toAdd (α := ZMod n)),ZMod.card]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  rw [Nat.card_eq_fintype_card] at hg
  have hd := total_limit G hg weight weight_range
  have hu := total_limit G hg (hit n) (hit_range n)
  rw [hc] at hd hu
  rw [score,one_div,inv_div]
  apply mem_closure_of_tendsto (hu.div hd (mass_pos G hn).ne')
  refine Eventually.of_forall fun k => ⟨G × (Fin k → C),inferInstance,inferInstance,?_⟩
  rw [beta_eq,Pi.div_apply,div_div_div_cancel_right₀ (by positivity)]

end OrderDensity
end
