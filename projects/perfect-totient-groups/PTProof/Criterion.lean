module

public import PTProof.Abelian
public import PTProof.Sharp

@[expose] public section

noncomputable section
namespace PT
variable {p n : ℕ} [Fact p.Prime] [NeZero n]

/-- A uniform criterion when p is a Mersenne prime. -/
theorem plane_criterion (hc : p.Coprime n) {k : ℕ} (hk : p+1 = 2^k)
    (hodd : p ≠ 2) :
    (PTGroup (Plane p n) ∧ ¬ PTNumber (Nat.card (Plane p n))) ↔
      ∃ s, Total ((p-1)*n.totient) s ∧ p^2*n+1 = (p+1)*(s+1) := by
  have hp : p.Prime := Fact.out
  have he : 2 ∣ (p-1)*n.totient := by
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two hodd
    exact dvd_mul_of_dvd_left (show 2 ∣ p-1 by omega) _
  have hpos : 0 < (p-1)*n.totient :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.totient_pos.mpr (NeZero.pos n))
  obtain ⟨s,hs⟩ := exists_even_total he hpos
  obtain ⟨v,hv,hveq⟩ := total_pow_two_scale he hs k
  obtain ⟨u,hu,hule⟩ := total_scale he hs p hp.pos
  have hlt : u < v := by
    rw [← hk,add_mul,one_mul] at hveq
    omega
  have hfact : p^2 - 1 = (p+1)*(p-1) := by
    have h1 := hp.one_lt
    zify [show 1 ≤ p by omega, show 1 ≤ p^2 by nlinarith]
    ring
  have hcard : (p^2*n).totient = p*((p-1)*n.totient) := by
    rw [Nat.totient_mul (hc.pow_left 2), Nat.totient_prime_pow hp (by decide : 0 < 2)]
    simp [mul_assoc]
  rw [← hk] at hv hveq
  rw [PTGroup,plane_card,plane_phi hc,hfact,mul_assoc,PTNumber,hcard]
  constructor
  · rintro ⟨hg,_⟩
    exact ⟨s,hs,by rw [total_unique hg hv, hveq]⟩
  · rintro ⟨t,ht,h⟩
    rw [total_unique ht hs] at h
    have e : p^2*n = v := by omega
    rw [e]
    exact ⟨hv,fun h' => hlt.ne (total_unique hu h')⟩

end PT
