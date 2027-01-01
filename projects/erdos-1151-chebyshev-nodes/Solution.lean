/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification from Formal Conjectures PR #12001.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic

/-!
# Chebyshev interpolation and three readings of Erdős problem 1151

For each positive row size, interpolate a continuous real function at the
Chebyshev roots on $[-1,1]$. We study finite real cluster values of these
interpolants. See the README for sources and the precise scope.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Erdos1151

/-- The $k$-th Chebyshev node in row $n$, indexed from zero. -/
def xNode (n k : ℕ) : ℝ :=
  Real.cos ((2 * k + 1) * Real.pi / (2 * n))

/-- Chebyshev nodes lie in the interpolation interval. -/
theorem xNode_mem_Icc (n k : ℕ) : xNode n k ∈ Set.Icc (-1 : ℝ) 1 :=
  Real.cos_mem_Icc _

/-- A row has no repeated nodes. -/
theorem xNode_injOn (n : ℕ) : Set.InjOn (xNode n) (Finset.range n) :=
  Finset.nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_T_real_nodup n)

/-- The Lagrange interpolant at the $n$ roots of $T_n$, evaluated at $x$. -/
def chebLagEval (x : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (n : ℕ) : ℝ :=
  Polynomial.eval x (Lagrange.interpolate (Finset.range n) (xNode n)
    (fun k => f ⟨xNode n k, Real.cos_mem_Icc _⟩))

/-- The set of finite real cluster values of a sequence. -/
def clusterSet (u : ℕ → ℝ) : Set ℝ :=
  {y | MapClusterPt y atTop u}

/-- Finite real subsequential limits of the interpolants at $x$, starting with one node. -/
def clusterValues (x : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Set ℝ :=
  clusterSet (fun m => chebLagEval x f (m + 1))

/-- Each node recurs in every odd multiple of its row, so its function value
is a cluster value of the interpolants. -/
theorem mem_clusterValues_xNode (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {n k : ℕ} (hk : k < n) :
    f ⟨xNode n k, xNode_mem_Icc n k⟩ ∈ clusterValues (xNode n k) f := by
  have hn : 1 ≤ n := by omega
  let row (m : ℕ) := (2 * m + 1) * n
  have hrow (m : ℕ) : 2 * m + 1 ≤ row m := Nat.le_mul_of_pos_right _ hn
  have hlim : Tendsto (fun m => row m - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_id
    change m ≤ row m - 1
    have := hrow m
    omega
  apply MapClusterPt.of_comp hlim
  apply Tendsto.mapClusterPt
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
  let j := (2 * m + 1) * k + m
  have hj : j ∈ Finset.range (row m) := by
    rw [Finset.mem_range]
    unfold j row
    nlinarith
  have hx : xNode (row m) j = xNode n k := by
    unfold xNode row j
    congr 1
    push_cast
    field_simp
    ring
  have he := Lagrange.eval_interpolate_at_node
    (fun i => f ⟨xNode (row m) i, xNode_mem_Icc _ _⟩) (xNode_injOn _) hj
  have hpos := hrow m
  simpa only [Function.comp_apply, Nat.sub_add_cancel (show 1 ≤ row m by omega),
    chebLagEval, hx] using he.symm

/-- The assertion for every prescribed point and every closed target fails.
At zero, all odd rows attain the original function value, ruling out the empty target. -/
theorem erdos_1151 :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ A : Set ℝ, IsClosed A → A ⊆ Set.Icc (-1 : ℝ) 1 →
      ∃ f, clusterValues x f = A := by
  intro h
  obtain ⟨f, hf⟩ := h 0 (by norm_num) ∅ isClosed_empty (Set.empty_subset _)
  have hm := mem_clusterValues_xNode f (show 0 < 1 by decide)
  have hzero : xNode 1 0 = 0 := by simp [xNode, Real.cos_pi_div_two]
  simp [hzero, hf] at hm

/-- Every point of the interval is a limit of Chebyshev nodes, one from each row. -/
theorem exists_tendsto_xNode (x : Set.Icc (-1 : ℝ) 1) :
    ∃ k : ℕ → ℕ, (∀ n, k n < n + 1) ∧
      Tendsto (fun n => xNode (n + 1) (k n)) atTop (𝓝 (x : ℝ)) := by
  obtain ⟨θ, hθ, hx⟩ := Real.surjOn_cos x.property
  let a := θ / Real.pi
  have ha : 0 ≤ a := div_nonneg hθ.1 Real.pi_pos.le
  have ha' : a ≤ 1 := (div_le_one Real.pi_pos).2 hθ.2
  refine ⟨fun n => ⌊a * n⌋₊, fun n => Nat.lt_succ_of_le ?_, ?_⟩
  · exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ a * (n : ℝ))).trans
      (mul_le_of_le_one_left (by positivity) ha')
  rw [← hx]
  apply Real.continuous_cos.continuousAt.tendsto.comp
  have hl := (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  have hd := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht := ((hl.add (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))).div
    (hd.const_add 1) (by norm_num)).mul_const Real.pi
  rw [add_zero, add_zero, div_one, show a * Real.pi = θ from div_mul_cancel₀ _ Real.pi_ne_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Pi.div_apply]
  field_simp

/-- If the set of points where the interpolants have a finite cluster value is closed,
it is the whole interval. -/
theorem erdos_1151.variants.domain (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    IsClosed {x ∈ Set.Icc (-1 : ℝ) 1 | (clusterValues x f).Nonempty} →
      {x ∈ Set.Icc (-1 : ℝ) 1 | (clusterValues x f).Nonempty} = Set.Icc (-1 : ℝ) 1 := by
  intro h
  refine Set.Subset.antisymm (fun x hx => hx.1) fun x hx => ?_
  obtain ⟨k, hk, ht⟩ := exists_tendsto_xNode ⟨x, hx⟩
  exact h.mem_of_tendsto ht (Eventually.of_forall fun n =>
    ⟨xNode_mem_Icc _ _, _, mem_clusterValues_xNode f (hk n)⟩)

/-- No single continuous function has cluster set $\{-1,1\}$ at every point of the
interval. -/
theorem erdos_1151.variants.simultaneous :
    ¬ ∃ f, ∀ x ∈ Set.Icc (-1 : ℝ) 1, clusterValues x f = {-1, 1} := by
  rintro ⟨f, hf⟩
  have hfin : ({-1, 1} : Set ℝ).Finite := by simp
  have hr : Set.range f ⊆ ({-1, 1} : Set ℝ) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk, ht⟩ := exists_tendsto_xNode x
    let u (n : ℕ) : Set.Icc (-1 : ℝ) 1 := ⟨xNode (n + 1) (k n), xNode_mem_Icc _ _⟩
    have hu : Tendsto u atTop (𝓝 x) := tendsto_subtype_rng.mpr ht
    apply hfin.isClosed.mem_of_tendsto ((f.continuous.tendsto x).comp hu)
    exact Eventually.of_forall fun n => hf (u n) (u n).property ▸ mem_clusterValues_xNode f (hk n)
  let _ : PreconnectedSpace (Set.Icc (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hs := (isPreconnected_range f.continuous).isDiscrete_iff_subsingleton.mp
    (hfin.isDiscrete.mono hr)
  let c := f ⟨0, by norm_num⟩
  have he (m : ℕ) : chebLagEval 0 f (m + 1) = c := by
    have hd : (Polynomial.C c).degree < (Finset.range (m + 1)).card := by
      rw [Finset.card_range]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos m)
    unfold chebLagEval
    rw [← Lagrange.eq_interpolate_of_eval_eq _ (f := Polynomial.C c) (xNode_injOn _) hd
      (fun i _ => by
        rw [Polynomial.eval_C]
        exact hs (Set.mem_range_self _) (Set.mem_range_self _)), Polynomial.eval_C]
  have hc (y : ℝ) (hy : y ∈ clusterValues 0 f) : y = c := by
    obtain ⟨φ, _, hφ⟩ := MapClusterPt.tendsto_subseq hy
    exact tendsto_nhds_unique hφ (by simp only [Function.comp_def, he]; exact tendsto_const_nhds)
  rw [hf 0 (by norm_num)] at hc
  exact absurd ((hc (-1) (by simp)).trans (hc 1 (by simp)).symm) (by norm_num)

end Erdos1151

end
