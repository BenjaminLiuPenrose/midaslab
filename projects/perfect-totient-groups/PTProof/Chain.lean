module

public import PTProof.Base

@[expose] public section

/-!
# Iteration up to the first one

The first term is x. Index k here corresponds to term k+1 in the paper.
In particular when x is already 1 the sum has just that one term.
-/

noncomputable section
namespace PT

/-- The Euler totient trajectory starting at x stops at its first 1 and sums to s. -/
def Total (x s : ℕ) : Prop :=
  ∃ k : ℕ, Nat.totient^[k] x = 1 ∧
    (∀ j < k, Nat.totient^[j] x ≠ 1) ∧
    ∑ j ∈ Finset.range (k+1), Nat.totient^[j] x = s

def PTGroup (G : Type) [Group G] : Prop := Total (phiG G) (Nat.card G)

def PTNumber (n : ℕ) : Prop := Total n.totient n

theorem total_unique {x s t : ℕ} (hs : Total x s) (ht : Total x t) : s = t := by
  obtain ⟨i,hi,hi',hsi⟩ := hs
  obtain ⟨j,hj,hj',htj⟩ := ht
  have e : i = j := le_antisymm (le_of_not_gt (fun h => hi' j h hj))
    (le_of_not_gt (fun h => hj' i h hi))
  subst j
  exact hsi.symm.trans htj

theorem total_one : Total 1 1 := by
  exact ⟨0,rfl,by simp,by simp⟩

theorem total_step {x y t : ℕ} (hx : 1 < x) (hy : x.totient = y)
    (ht : Total y t) : Total x (x + t) := by
  obtain ⟨k,he,hfirst,hs⟩ := ht
  refine ⟨k+1, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply,hy,he]
  · rintro (_|j) hj
    · exact hx.ne'
    · rw [Function.iterate_succ_apply,hy]
      exact hfirst j (Nat.lt_of_succ_lt_succ hj)
  · rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, hy, hs, Function.iterate_zero_apply, add_comm]

theorem total_two_pow (k : ℕ) : Total (2 ^ k) (2 ^ (k+1) - 1) := by
  induction k with
  | zero => exact total_one
  | succ k ih =>
    have hx : 1 < 2^(k+1) := Nat.one_lt_pow (by omega) (by decide)
    have h : Nat.totient (2^(k+1)) = 2^k := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    rw [show 2 ^ (k+1+1) - 1 = 2^(k+1) + (2^(k+1) - 1) by rw [pow_succ 2 (k+1)]; omega]
    exact total_step hx h ih

end PT
