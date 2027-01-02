module
public import SquareProof.Tree

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


variable {k lo m D n r a : ℕ}

theorem complete (hm : 0 < m) (hl : 2 ≤ lo) (hr : 0 < r) (ha : Above lo r)
    (hw : D*L r ∣ (m*r)^2) (ht : ¬ 2^(k+1) ∣ L r) :
    m*r ∈ tree k lo m D := by
  induction k using Nat.strong_induction_on generalizing lo m D r with
  | ind k ih =>
  by_cases h1 : r = 1
  · subst r
    rw [mul_one] at hw ⊢
    exact finish _ _ ((dvd_mul_right _ _).trans hw)
  obtain ⟨p,e,s,hp,h,he,hs,hsa,rfl⟩ := splitOff hr h1 ha
  have co := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ s from
    fun d => lt_irrefl p (hsa p hp d))
  have eq := L_mul (pow_pos hp.pos e) hs (co.pow_left e)
  rw [L_pow hp] at eq
  rw [eq] at hw ht
  have hd : 2 ∣ block p e := budget (hp.odd_of_ne_two (hl.trans_lt h).ne') (k:=1) (by omega)
  cases k with
  | zero => exact False.elim (ht (hd.trans (dvd_mul_right _ _)))
  | succ k =>
    have hk : ¬ 2^(k+1) ∣ L s := by
      intro d
      apply ht
      rw [pow_succ']; exact mul_dvd_mul hd d
    have hz : (p,e) ∈ choices (k+1) lo m D := by
      apply can_choose hm hp hl h he hsa
      · rw [← mul_pow]
        exact (show D*block p e ∣ D*(block p e * L s) by
          rw [← mul_assoc];exact dvd_mul_right _ _).trans hw
      · exact fun d => ht (d.trans (dvd_mul_right _ _))
    rw [tree,mem_union,mem_biUnion,← mul_assoc]
    rw [← mul_assoc,← mul_assoc] at hw
    exact Or.inr ⟨(p,e),hz,ih k (Nat.lt_succ_self _) (Nat.mul_pos hm (pow_pos hp.pos e))
      hp.two_le hs hsa hw hk⟩


theorem above_two : Above 2 r ↔ ¬ 2 ∣ r := by
  constructor
  · exact fun h hd => lt_irrefl 2 (h 2 Nat.prime_two hd)
  · intro h p hp hd
    exact lt_of_le_of_ne hp.two_le fun e => h (e.symm ▸ hd)

theorem max_two (h : ¬ 2 ∣ r) (a : ℕ) : ¬ 2^(2*a+1) ∣ (2^a*r)^2 := by
  rw [mul_pow,← pow_mul,mul_comm a,pow_succ]
  intro d
  exact h (Nat.prime_two.dvd_of_dvd_pow
    (Nat.dvd_of_mul_dvd_mul_left (by positivity) d))

theorem generated (hr : 0 < r) (ho : ¬ 2 ∣ r) :
    Good (2^a*r) ↔ 2^a*r ∈ answers a := by
  have hp : 0 < 2^a := by positivity
  unfold answers
  rw [← L_pow Nat.prime_two]
  constructor
  · intro h
    have hd := (good_iff (Nat.mul_pos hp hr)).mp h
    rw [L_mul hp hr ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left _)] at hd
    exact complete hp le_rfl hr (above_two.mpr ho) hd
      (fun d => max_two ho a ((d.trans (dvd_mul_left _ _)).trans hd))
  · exact fun hn => (sound hp (fun p h d =>
      ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp (h.dvd_of_dvd_pow d)).le) hn).1

theorem membership (hn : 0 < n) :
    n ∈ answers a ↔ Good n ∧ ∃ r, ¬ 2 ∣ r ∧ n = 2^a*r := by
  constructor
  · unfold answers
    rw [← L_pow Nat.prime_two]
    intro ht
    obtain ⟨hg,r,ha,eq⟩ := sound (show 0 < 2^a by positivity) (fun p h d =>
      ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp (h.dvd_of_dvd_pow d)).le) ht
    exact ⟨hg,r,above_two.mp ha,eq⟩
  · rintro ⟨hg,r,ho,rfl⟩
    exact (generated (Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hn) ho).mp hg

theorem classification (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] :
    PSOS (G × G) ↔ ∃ a, Nat.card G ∈ answers a := by
  rw [criterion]
  constructor
  · intro h
    obtain ⟨a,r,ho,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' 2 (by decide)
    exact ⟨a,(membership Nat.card_pos).mpr ⟨h,r,ho,eq⟩⟩
  · rintro ⟨a,ha⟩
    exact ((membership Nat.card_pos).mp ha).1

end
end Square
