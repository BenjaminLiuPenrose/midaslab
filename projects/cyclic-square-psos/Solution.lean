module
public import SquareProof.Jump

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


variable {n a : ℕ}

theorem positive (ht : n ∈ answers a) : 0 < n := by
  unfold answers at ht
  rw [← L_pow Nat.prime_two] at ht
  obtain ⟨-,r,ha,rfl⟩ := sound (show 0 < 2^a by positivity) (fun p h d =>
    ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp (h.dvd_of_dvd_pow d)).le) ht
  exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero fun he =>
    above_two.mp ha (he ▸ dvd_zero _))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem large_block : 10^6000 < block 2 256 := by decide +kernel

set_option exponentiation.threshold 6001 in
theorem large (hn : 0 < n) (h : Good n) (hd : 2^256 ∣ n) : 10^3000 < n := by
  have ht : L (2^256) ∣ n^2 := (L_dvd (by positivity)).mpr fun d he => h d (he.trans hd)
  rw [L_pow Nat.prime_two] at ht
  have hg := lt_of_lt_of_le large_block (Nat.le_of_dvd (pow_pos hn _) ht)
  by_contra! hle
  have he := Nat.pow_le_pow_left hle 2
  rw [← pow_mul] at he
  exact hg.not_ge he

theorem gap (hn : 0 < n) (h : Good n) :
    n = 1 ∨ n = 6 ∨ n = 840 ∨ (2^256 ∣ n ∧ 10^3000 < n) := by
  obtain ⟨a,r,ho,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  by_cases ha : a ≤ 3
  · exact (tiny h (Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hn) ho ha).imp_right
      (Or.imp_right Or.inl)
  · have hd := (pow_dvd_pow 2 (jump h ho (by omega))).trans (dvd_mul_right _ r)
    exact .inr (.inr (.inr ⟨hd,large hn h hd⟩))

theorem original (hn : 0 < n) :
    PSOS (Multiplicative (ZMod n) × Multiplicative (ZMod n)) ↔
    ∃ a, n ∈ answers a := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [classification, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem initial_segment (hn : 0 < n) (hb : n ≤ 10^3000) :
    PSOS (Multiplicative (ZMod n) × Multiplicative (ZMod n)) ↔
    n = 1 ∨ n = 6 ∨ n = 840 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [criterion, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  constructor
  · intro h
    rcases gap hn h with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (h.2.not_ge hb).elim
  · rintro (rfl|rfl|rfl)
    · exact units
    · exact six
    · exact eightForty

end
end Square
