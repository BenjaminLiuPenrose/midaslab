module

public import Mathlib

/-!
# Squares of cyclic groups with perfect subgroup order subsets

A finite group has perfect subgroup order subsets if the number of subgroups of each occurring
order divides the group order. For the square of a cyclic group of order n, a terminating search
parametrized by the exact power of two dividing n outputs all solutions, with no size bound on
n. The only solutions up to 10^3000 are 1, 6 and 840. For each positive d, only finitely many
solutions are not divisible by d. Whether the full set of solutions is finite remains open.

Source of the question: Addendum to “On finite groups with perfect subgroup order subsets”, Marius Tărnăuceanu,
https://www.math.uaic.ro/~martar/pdf/articole/articol%2094.pdf#page=3

The proofs are in `Solution.lean`. The placeholders below are deliberate.
-/

@[expose] public section

section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical
variable (G : Type*) [CommGroup G]

/-- `X` has perfect subgroup order subsets: for each order of a subgroup, the number of
subgroups of that order divides the order of `X`. -/
def PSOS (X : Type*) [Group X] : Prop :=
  ∀ S : Subgroup X, Nat.card {T : Subgroup X // Nat.card T = Nat.card S} ∣ Nat.card X
variable [Finite G] {u v m : ℕ}
variable [IsCyclic G]

/-- Every divisor `m` of `n` has a divisor sum dividing `n²`. By the known subgroup count this
is the property `PSOS` for the square of a cyclic group of order `n`. -/
def Good (n : ℕ) : Prop := ∀ m, m ∣ n → sigma 1 m ∣ n^2
end
end Square
end

section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical
open scoped Pointwise
variable {n m t p e k : ℕ}

/-- The sum `1 + p + ... + p^i`. -/
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)

/-- The least common multiple of the sums `1 + p + ... + p^j` for `j ≤ i`. -/
def block (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.lcm (block p i) (geom p (i+1))
end
end Square
end

section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical

/-- The part of `m²` left after cancelling its greatest common divisor with `D`. -/
def spare (m D : ℕ) := m^2 / Nat.gcd (m^2) D

/-- The part of `D` not yet absorbed by `m²`. -/
def due (m D : ℕ) := D / Nat.gcd (m^2) D
end
end Square
end

section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical

/-- The finite list of candidates for the next prime. Each is above `lo`, is one less than a
divisor of the spare part, and is at most the least prime factor of the part still due. -/
def allowed (lo m D : ℕ) : Finset ℕ :=
  (((spare m D).divisors.image (fun d => d-1)).filter fun p =>
    p.Prime ∧ lo < p ∧ (due m D = 1 ∨ p ≤ (due m D).minFac))

/-- Candidate next primes and exponents, subject to a bound on the power of two consumed. -/
def choices (k lo m D : ℕ) : Finset (ℕ × ℕ) :=
  ((allowed lo m D) ×ˢ (Ico 1 (2^(k+1)-1))).filter fun z =>
    ¬ 2^(k+1) ∣ block z.1 z.2

/-- Output `m` when the accumulated requirement `D` divides `m²`. -/
def emit (m D : ℕ) : Finset ℕ := if D ∣ m^2 then {m} else ∅

/-- The finite search with a bounded number `k` of further primes, in increasing order. `m` is
the current integer and `D` the product of the divisor-sum requirements. -/
def tree : ℕ → ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, m, D => emit m D
  | k+1, lo, m, D => emit m D ∪ (choices (k+1) lo m D).biUnion fun z =>
      tree k z.1 (m*z.1^z.2) (D*block z.1 z.2)

/-- The finite set produced for the exact power `2^a`. At most `2a` odd primes can occur. -/
def answers (a : ℕ) := tree (2*a) 2 (2^a) (block 2 a)
end
end Square
end

section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical
variable {a d n r u b : ℕ}

/-- For each positive `d`, only finitely many positive solutions fail to be divisible by `d`.
This does not decide whether the set of all solutions is finite. -/
theorem finite_exceptions (hd : 0 < d) :
    {n : ℕ | 0 < n ∧ Good n ∧ ¬ d ∣ n}.Finite := by
  sorry
end
end Square
end

section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical
variable {n a : ℕ}

/-- Tărnăuceanu (2017), Section 3. The square of the cyclic group of positive order `n` has
perfect subgroup order subsets exactly when `n` is output by the finite search for some exponent
of two. -/
theorem original (hn : 0 < n) :
    PSOS (Multiplicative (ZMod n) × Multiplicative (ZMod n)) ↔
    ∃ a, n ∈ answers a := by
  sorry

/-- The only solutions up to `10^3000` are `1`, `6` and `840`. -/
theorem initial_segment (hn : 0 < n) (hb : n ≤ 10^3000) :
    PSOS (Multiplicative (ZMod n) × Multiplicative (ZMod n)) ↔
    n = 1 ∨ n = 6 ∨ n = 840 := by
  sorry
end
end Square
end
