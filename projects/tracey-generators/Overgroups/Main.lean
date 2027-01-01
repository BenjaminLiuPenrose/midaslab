module

public import Overgroups.Sylow
public import Overgroups.Printed
public import Overgroups.Encoding
public import Overgroups.Threshold

@[expose] public section

/-! Fourth powers keep all counting estimates in the natural numbers. -/
namespace Overgroups
open Finset
variable {G : Type} [Group G] [Finite G]

/-- The relative generator estimate needed only for subintervals above H. -/
def ShortTuples (H : Subgroup G) : Prop :=
  ∀ L K : Subgroup G, H ≤ L → L ≤ K → ∀ b : ℕ,
    (∀ p, (L.relIndex K).factorization p ≤ b) →
    ∃ g : Fin (b + 1) → G, Relative L K g

/-- Upper bound on the number of exceptional primes plus the residual threshold. -/
def allowance (n d : ℕ) := (bigOmega n - largest n + 2*d + d * (d-1) / 2 - 1) / d

/-- A family of estimates indexed by the averaging length d. -/
theorem adaptive (H : Subgroup G) (short : ShortTuples H) (d : ℕ) (hd : 0 < d) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (largest H.index + 4 * allowance H.index d) := by
  obtain ⟨t,-,ht⟩ := threshold H.index d hd
  have ht' : slots t + (above H.index t).card ≤ allowance H.index d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have sub : above H.index t ⊆ H.index.primeFactors := filter_subset _ _
  have ha (p : ℕ) (hp : p ∈ above H.index t) :
      H.index.factorization p ≤ largest H.index := Finset.le_sup (sub hp)
  have hb (p : ℕ) (hp : p ∉ above H.index t) : H.index.factorization p ≤ t := by
    by_cases hx : p ∈ H.index.primeFactors
    · exact le_of_not_gt fun h => hp (mem_filter.mpr ⟨hx,h⟩)
    rw [outside_zero H.index_ne_zero hx]
    exact Nat.zero_le _
  have f (L K : Subgroup G) (hHL : H ≤ L) (hLK : L ≤ K)
      (h : ∀ p ∈ above H.index t, ¬ p ∣ L.relIndex K) :
      ∃ g : Fin (slots t) → G, Relative L K g := by
    have htail := tail_le H L K hHL hLK h t hb
    by_cases ht0 : t = 0
    · apply relative_of_omega hLK
      unfold bigOmega
      have hz : ∀ p, (L.relIndex K).factorization p = 0 := fun p =>
        Nat.eq_zero_of_le_zero (ht0 ▸ htail p)
      simp [hz]
    · rw [slots, ite_eq_right ht0]
      exact short L K hHL hLK t htail
  exact (encode_bound H _ _ (slots t) sub ha (sylow_capped H) f).trans
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero H.index_ne_zero) (by omega))

theorem quarter_of_short (H : Subgroup G) (short : ShortTuples H) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (bigOmega H.index + 13) := by
  refine (adaptive H short 4 (by decide)).trans
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero H.index_ne_zero) ?_)
  have := largest_le H.index
  unfold allowance
  omega

/-- Palcoux–Spiga's quarter-exponent question reduced to the published
permutation-group theorem of Tracey. -/
theorem quarter_of_tracey (T : Tracey) (H : Subgroup G) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (bigOmega H.index + 13) :=
  quarter_of_short H fun _ _ _ h => relative_of_tracey T h

/-- A version requiring no permutation-group theorem. The unselected
prime powers are paid for according to their total multiplicity. -/
theorem quarter_with_tail (H : Subgroup G) (s : Finset ℕ) (a : ℕ)
    (hs : s ⊆ H.index.primeFactors)
    (ha : ∀ p ∈ s, H.index.factorization p ≤ a) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^
      (a + 4*s.card + 4 * ∑ p ∈ H.index.primeFactors \ s, H.index.factorization p) := by
  apply encode_bound H s a _ hs ha (sylow_capped H)
  intro L K hHL hLK nd
  apply relative_of_omega hLK
  have hd := (Subgroup.relIndex_dvd_index_of_le hLK).trans (Subgroup.index_dvd_of_le hHL)
  have hfac := (Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero H.index_ne_zero hd) H.index_ne_zero).mpr hd
  have hsub : (L.relIndex K).primeFactors ⊆ H.index.primeFactors \ s := by
    intro p hp
    exact mem_sdiff.mpr ⟨Nat.primeFactors_mono hd H.index_ne_zero hp,
      fun hin => nd p hin (Nat.dvd_of_mem_primeFactors hp)⟩
  exact (sum_le_sum (fun p _ => hfac p) (s := (L.relIndex K).primeFactors)).trans
    (sum_le_sum_of_subset hsub)

/-- The quarter-exponent bound for all indices supported on at most four primes. -/
theorem quarter_four_primes (H : Subgroup G) (h : H.index.primeFactors.card ≤ 4) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (bigOmega H.index + 13) := by
  have he (p : ℕ) (hp : p ∈ H.index.primeFactors) :
      H.index.factorization p ≤ largest H.index := Finset.le_sup hp
  have hq := quarter_with_tail H _ _ (show H.index.primeFactors ⊆ _ from Subset.rfl) he
  simp at hq
  have := spread H.index
  exact hq.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero H.index_ne_zero) (by omega))
end Overgroups
