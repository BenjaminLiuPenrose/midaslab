module
public import MetacyclicProof.Alignment

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {A : Type*} (u : ℕ → A)
  (shift : ∀ i j, u (i+j) = u i ↔ u j = u 0)

include shift in
theorem repeat_at {j : ℕ} (h : u j = u 0) (i k : ℕ) : u (i+k*j) = u i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← add_assoc,(shift _ _).mpr h,ih]

include shift in
theorem cycle_data {d : ℕ} (hd : 0 < d) (hr : u d = u 0) :
    ∃ t : ℕ, 0 < t ∧ (∀ i, u i = u 0 ↔ t ∣ i) ∧
      ((range d).image u).card = t := by
  have ex : ∃ t, 0 < t ∧ u t = u 0 := ⟨d,hd,hr⟩
  let t := Nat.find ex
  have ht : 0 < t ∧ u t = u 0 := Nat.find_spec ex
  have htd : t ≤ d := Nat.find_min' ex ⟨hd,hr⟩
  have hm (j : ℕ) (hj : 0 < j) (he : u j = u 0) : t ≤ j := Nat.find_min' ex ⟨hj,he⟩
  have red (i : ℕ) : u i = u (i%t) := by
    have h := repeat_at u shift ht.2 (i%t) (i/t)
    rw [mul_comm (i/t),Nat.mod_add_div] at h
    exact h
  have inj : Set.InjOn u ↑(range t) := by
    have aux {i j : ℕ} (hj : j < t) (hl : i < j) (h : u i = u j) : False := by
      have hh : u (j-i) = u 0 := by
        apply (shift i _).mp
        rw [Nat.add_sub_of_le hl.le,h]
      have := hm _ (by omega : 0 < j-i) hh
      omega
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (aux (mem_range.mp hj) h eq).elim
    · exact h
    · exact (aux (mem_range.mp hi) h eq.symm).elim
  refine ⟨t,ht.1,?_,?_⟩
  · intro i
    rw [red i,Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro he
      by_contra hn
      exact (Nat.mod_lt i ht.1).not_ge (hm _ (Nat.pos_of_ne_zero hn) he)
    · intro he
      rw [he]
  · have eq : (range d).image u = (range t).image u := by
      refine Finset.Subset.antisymm ?_ (image_mono u (range_mono htd))
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt i ht.1),(red i).symm⟩
    rw [eq,card_image_iff.mpr inj,card_range]

include shift in
theorem check_primes {d m : ℕ} (hd : 0 < d) (hr : u d = u 0) (hm : 0 < m) :
    ((range d).image u).card = m ↔
      u m = u 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → u (m/p) ≠ u 0 := by
  obtain ⟨t,ht,ret,hcard⟩ := cycle_data u shift hd hr
  simp only [hcard,ret,ne_eq]
  constructor
  · rintro rfl
    refine ⟨dvd_refl _,fun p hp h ht' => ?_⟩
    exact (Nat.div_lt_self ht hp.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd ht h) hp.pos) ht')
  · rintro ⟨⟨k,rfl⟩,h⟩
    by_cases h1 : k = 1
    · rw [h1,mul_one]
    have hp := Nat.minFac_prime h1
    have hq := Nat.minFac_dvd k
    have hd' := hq.trans (dvd_mul_left k t)
    apply False.elim
    apply h k.minFac hp hd'
    rw [Nat.dvd_div_iff_mul_dvd hd',mul_comm]
    exact mul_dvd_mul_left t hq

end
end MetaCsd
