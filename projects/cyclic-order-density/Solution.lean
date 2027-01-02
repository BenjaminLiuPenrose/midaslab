module
public import DensityProof.Crossing

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

/-- The requested density, including both endpoints. -/
theorem density {n : ℕ} (hn : 2 < n) : closure (values n) = Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_Icc
    rintro _ ⟨G,_,_,rfl⟩
    exact beta_range n G
  · rw [← closure_Ioo zero_ne_one]
    apply closure_minimal _ isClosed_closure
    intro x hx
    rw [← closure_closure]
    obtain ⟨hx0,hx1⟩ := hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hyy⟩ := exists_between (lt_min (lt_add_of_pos_right x hε) hx1)
    obtain ⟨hye,hy1⟩ := lt_min_iff.mp hyy
    have hy0 := hx0.trans hy
    obtain ⟨G,hG,hF,hl,hu⟩ := crossing hn.le ((le_div_iff₀ hy0).mpr (by simpa using hy1.le))
      (one_div_lt_one_div_of_lt hx0 hy)
    have hs := (one_div_pos.mpr hy0).trans hl
    have ex : x < 1 / score n G := by simpa using one_div_lt_one_div_of_lt hs hu
    have ey : 1 / score n G < y := by
      simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hy0) hl
    refine ⟨1 / score n G,stable G (by omega),?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ex)]
    linarith
end OrderDensity
end
