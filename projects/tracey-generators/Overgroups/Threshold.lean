module

public import Overgroups.Arithmetic

@[expose] public section

/-! Sorting the prime exponents is unnecessary. Average the cost over
a short interval of integer thresholds. -/
namespace Overgroups
open Finset

def largest (n : ℕ) := n.primeFactors.sup n.factorization

def above (n t : ℕ) := n.primeFactors.filter (fun p => t < n.factorization p)

private theorem column_sum (n d : ℕ) :
    ∑ t ∈ range d, (above n t).card ≤ bigOmega n - largest n + d := by
  let f (p : ℕ) := ∑ t ∈ range d, if t < n.factorization p then 1 else 0
  have hf (p : ℕ) (k : ℕ) (hk : d ≤ k ∨ n.factorization p ≤ k) : f p ≤ k := by
    have sub : (range d).filter (fun t => t < n.factorization p) ⊆ range k := by
      intro t ht
      rw [mem_filter, mem_range] at ht
      rw [mem_range]
      omega
    simpa only [f, ← card_filter, card_range] using card_le_card sub
  have hsum : (∑ t ∈ range d, (above n t).card) = ∑ p ∈ n.primeFactors, f p := by
    unfold above f
    simp_rw [card_filter]
    rw [sum_comm]
  rw [hsum]
  by_cases ht : n.primeFactors.Nonempty
  · obtain ⟨q,hq,hmax⟩ := exists_mem_eq_sup _ ht n.factorization
    have hrem : ∑ p ∈ n.primeFactors.erase q, f p ≤
        ∑ p ∈ n.primeFactors.erase q, n.factorization p :=
      sum_le_sum fun p _ => hf p _ (Or.inr le_rfl)
    unfold bigOmega largest
    rw [← sum_erase_add _ f hq, ← sum_erase_add _ n.factorization hq, hmax]
    have hq' := hf q d (Or.inl le_rfl)
    omega
  · rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]
    exact Nat.zero_le _

/-- If all primes are recorded there are no missing generators. -/
def slots (t : ℕ) := if t = 0 then 0 else t + 1

private theorem sum_slots (d : ℕ) (hd : 0 < d) :
    (∑ i ∈ range d, slots i) + 1 = d * (d-1)/2 + d := by
  calc
    _ = ∑ i ∈ range d, (i + 1) := by
      rw [← sum_erase_add _ slots (mem_range.mpr hd), ← sum_erase_add _ (fun i => i + 1) (mem_range.mpr hd)]
      have he : (∑ i ∈ (range d).erase 0, slots i) =
          ∑ i ∈ (range d).erase 0, (i+1) :=
        sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
      simp [he, show slots 0 = 0 by rfl]
    _ = _ := by simp [sum_add_distrib, sum_range_id]

theorem threshold (n d : ℕ) (hd : 0 < d) :
    ∃ t : ℕ, t < d ∧
      d * (slots t + (above n t).card) ≤ bigOmega n - largest n + 2*d + d * (d-1) / 2 - 1 := by
  obtain ⟨t,ht,hm⟩ := exists_min_image (range d) (fun i => slots i + (above n i).card)
    ⟨0,mem_range.mpr hd⟩
  refine ⟨t,mem_range.mp ht,?_⟩
  calc
    _ = ∑ _i ∈ range d, (slots t + (above n t).card) := by simp
    _ ≤ ∑ i ∈ range d, (slots i + (above n i).card) := sum_le_sum hm
    _ ≤ _ := by
      rw [sum_add_distrib]
      have := sum_slots d hd
      have := column_sum n d
      omega

theorem largest_le (n : ℕ) : largest n ≤ bigOmega n :=
  Finset.sup_le fun _ hp => single_le_sum (f := n.factorization) (fun _ _ => Nat.zero_le _) hp

theorem spread (n : ℕ) : largest n + n.primeFactors.card ≤ bigOmega n + 1 := by
  by_cases h : n.primeFactors.Nonempty
  · obtain ⟨p,hp,hmax⟩ := exists_mem_eq_sup _ h n.factorization
    have hs : (∑ _q ∈ n.primeFactors.erase p, 1) ≤ ∑ q ∈ n.primeFactors.erase p, n.factorization q := by
      refine sum_le_sum fun q hq => Nat.one_le_iff_ne_zero.mpr ?_
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact (mem_erase.mp hq).2
    simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hp] at hs
    unfold largest bigOmega
    rw [hmax, ← sum_erase_add _ _ hp]
    omega
  · simp [largest, bigOmega, not_nonempty_iff_eq_empty.mp h]
end Overgroups
