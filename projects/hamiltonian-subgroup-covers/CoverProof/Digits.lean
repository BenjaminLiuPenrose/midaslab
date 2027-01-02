module
public import CoverProof.Slice

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {p m D : ℕ} {x z : G}

omit [Finite G] in
theorem same_digit (hp : p.Prime) (hz : z^(p^D) = 1) (hne : z ≠ 1) {a b : ℕ}
    (he : z^a = z^b) : a % p = b % p := by
  have hf : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pow_pos hp.pos _,hz⟩
  obtain ⟨k,hk,he'⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hz)
  have hpos : 1 ≤ k := by
    by_contra! hc
    rw [show k = 0 by omega,pow_zero] at he'
    exact hne (orderOf_eq_one_iff.mp he')
  have hdiv : p ∣ orderOf z := he'.symm ▸ dvd_pow_self _ (by omega : k ≠ 0)
  exact (hf.pow_eq_pow_iff_modEq.mp he).of_dvd hdiv

omit [Finite G] in
theorem distinct_digit (hp : p.Prime) (hz : z^(p^D) = 1)
    {i j a b : ℕ} (h : i ≤ j) (ha : 0 < a) (hl : a < p) (hr : b < p)
    (he : (z^(p^i))^a = (z^(p^j))^b) (hn : (z^(p^i))^a ≠ 1) :
    i = j ∧ a = b := by
  have hn' : z^(p^i) ≠ 1 := fun e => hn (by rw [e,one_pow])
  have hz' : (z^(p^i))^(p^D) = 1 := by rw [pow_right_comm,hz,one_pow]
  have hpow : (z^(p^j))^b = (z^(p^i))^(p^(j-i)*b) := by
    rw [pow_mul,← pow_mul z (p^i),← pow_add,Nat.add_sub_of_le h]
  have e := same_digit hp hz' hn' (he.trans hpow)
  rw [Nat.mod_eq_of_lt hl] at e
  rcases h.eq_or_lt with rfl|hlt
  · rw [Nat.sub_self,pow_zero,one_mul,Nat.mod_eq_of_lt hr] at e
    exact ⟨rfl,e⟩
  · rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j-i ≠ 0)) _)] at e
    omega

omit [Finite G] in
theorem digit_injective (hp : p.Prime) (hz : z^(p^D) = 1)
    (hn : ∀ i < m, z^(p^i) ≠ 1)
    (u : Fin m × Fin (p-1)) : (z^(p^u.1.val))^(u.2.val+1) ≠ 1 := by
  have h := hn u.1.val u.1.isLt
  intro he
  have e := same_digit hp (z := z^(p^u.1.val)) (D := D)
    (by rw [pow_right_comm,hz,one_pow]) h (he.trans (pow_zero _).symm)
  rw [Nat.mod_eq_of_lt (by omega : u.2.val+1 < p),Nat.zero_mod] at e
  omega

omit [Finite G] in
theorem digit_unique (hp : p.Prime) (hz : z^(p^D) = 1)
    {u v : Fin m × Fin (p-1)}
    (he : (z^(p^u.1.val))^(u.2.val+1) = (z^(p^v.1.val))^(v.2.val+1))
    (hn : (z^(p^u.1.val))^(u.2.val+1) ≠ 1) : u = v := by
  rcases le_total u.1.val v.1.val with h|h
  · obtain ⟨e,e'⟩ := distinct_digit hp hz h (by omega) (by omega) (by omega) he hn
    exact Prod.ext (Fin.ext e) (Fin.ext (by omega))
  · obtain ⟨e,e'⟩ := distinct_digit hp hz h (by omega) (by omega) (by omega) he.symm
      (he ▸ hn)
    exact Prod.ext (Fin.ext e.symm) (Fin.ext (by omega))

end
end SubCovers
