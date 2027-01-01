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

/-- The assertion for every prescribed point and every closed target fails.
At zero, all odd rows attain the original function value, ruling out the empty target. -/
theorem erdos_1151 :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ A : Set ℝ, IsClosed A → A ⊆ Set.Icc (-1 : ℝ) 1 →
      ∃ f, clusterValues x f = A := by
  sorry

/-- If the set of points where the interpolants have a finite cluster value is closed,
it is the whole interval. -/
theorem erdos_1151.variants.domain (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    IsClosed {x ∈ Set.Icc (-1 : ℝ) 1 | (clusterValues x f).Nonempty} →
      {x ∈ Set.Icc (-1 : ℝ) 1 | (clusterValues x f).Nonempty} = Set.Icc (-1 : ℝ) 1 := by
  sorry

/-- No single continuous function has cluster set $\{-1,1\}$ at every point of the
interval. -/
theorem erdos_1151.variants.simultaneous :
    ¬ ∃ f, ∀ x ∈ Set.Icc (-1 : ℝ) 1, clusterValues x f = {-1, 1} := by
  sorry

end Erdos1151

end
