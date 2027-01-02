module
public import DensityProof.Weights

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

variable {C : Type} [Group C] [Fintype C]

theorem full {g : C} (hg : orderOf g = Fintype.card C)
    {k : ℕ} (v : Fin k → C) (h : ¬ ∀ i, v i ≠ g) :
    orderOf v = Fintype.card C := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    ext j
    rw [Pi.pow_apply,Pi.one_apply]
    exact pow_card_eq_one
  · rw [← hg,← hi]
    exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [← Pi.pow_apply,pow_orderOf_eq_one,Pi.one_apply])

theorem mean_limit {g : C} (hg : orderOf g = Fintype.card C)
    (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (∑ v : Fin k → C, f (orderOf v)) / (Fintype.card C : ℝ)^k)
      atTop (𝓝 (f (Fintype.card C))) := by
  let D := {x : C // x ≠ g}
  have hlt : (Fintype.card D : ℝ) < Fintype.card C := by
    exact_mod_cast (Fintype.card_subtype_lt (p := fun x => x ≠ g) (x := g) (not_not.mpr rfl))
  have hc : (0 : ℝ) < Fintype.card C := by positivity
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (Nat.cast_nonneg _) hc.le)
      ((div_lt_one hc).mpr hlt))
  have hp : (0 : ℝ) < (Fintype.card C : ℝ)^k := pow_pos hc k
  have hcc : ∑ _ : Fin k → C, f (Fintype.card C) =
      (Fintype.card C : ℝ)^k * f (Fintype.card C) := by
    simp
  rw [Real.norm_eq_abs,div_sub' hp.ne',← hcc,← sum_sub_distrib,
    abs_div,abs_of_pos hp,div_pow]
  apply div_le_div_of_nonneg_right _ hp.le
  let bad := fun v : Fin k → C => ∀ i, v i ≠ g
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v : Fin k → C, if bad v then (1 : ℝ) else 0 := by
      refine sum_le_sum fun v _ => ?_
      by_cases h : bad v
      · rw [ite_eq_left h,abs_le]
        exact ⟨by linarith [(hf (orderOf v)).1,(hf (Fintype.card C)).2],
          by linarith [(hf (orderOf v)).2,(hf (Fintype.card C)).1]⟩
      · rw [ite_eq_right h,full hg v h,sub_self,abs_zero]
    _ = (Fintype.card D : ℝ)^k := by
      have e : {v : Fin k → C // bad v} ≃ (Fin k → D) := 
        Equiv.subtypePiEquivPi (β := fun _ : Fin k => C) (p := fun _ x => x ≠ g)
      have eq := Fintype.card_congr e
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype] at eq
      simp [eq]

def mass (n : ℕ) (G : Type) [Group G] [Fintype G] (f : ℕ → ℝ) : ℝ :=
  ∑ x : G, f ((orderOf x).lcm n)

theorem total_limit (G : Type) [Group G] [Fintype G] {g : C}
    (hg : orderOf g = Fintype.card C)
    (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (∑ y : G × (Fin k → C), f (orderOf y)) / (Fintype.card C : ℝ)^k)
      atTop (𝓝 (mass (Fintype.card C) G f)) := by
  simp only [Fintype.sum_prod_type,Finset.sum_div,Prod.orderOf,mass]
  apply tendsto_finsetSum
  intro x _
  simpa only [Finset.sum_div] using mean_limit hg (fun m => f ((orderOf x).lcm m)) (fun m => hf _)

end OrderDensity
end
