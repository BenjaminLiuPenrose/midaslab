module

public import MeasureProof.Layer

@[expose] public section
open Subgroup

namespace CD

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]


variable [Finite G]

theorem obstruction (pg : IsPGroup p G) (h : Roots G p)
    (hlo : ∀ x : G, Nat.card G ≤ orderOf x * Nat.card (centralizer ({x} : Set G)))
    (hhi : ∀ x : G, orderOf x ^ 2 ≤ p * Nat.card G)
    (hcent : ∀ y : G, (y ^ p) ^ p = 1 → y ^ p ≠ 1 → y ∉ center G)
    {n : ℕ} (hn : Nat.card G = p^n) (hn0 : 0 < n) : Odd n := by
  by_cases he : n = 1
  · exact he.symm ▸ odd_one
  have hl : p < Nat.card G := by
    rw [hn]
    exact (pow_one p).symm.trans_lt ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr (by omega))
  obtain ⟨y,hy,ny,d,hr,hk,hpow⟩ := layer pg h hl
  have oy := square_order hy ny pg
  have op (x : G) (hx : x ∉ d.ker) : (x ^ p) ^ p = 1 := by
    by_contra hc
    have a := contains h pg hy hc ((hk _).mp (hpow x))
    apply hx
    rw [hk]
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp a
    rw [← hi]
    exact ((Commute.refl x).pow_right p).zpow_right _
  obtain ⟨x,hx⟩ : ∃ x, x ∉ d.ker := by
    by_contra! hall
    exact hcent y hy ny (mem_center_iff.mpr fun t => (hk t).mp (hall t))
  have nx : x ^ p ≠ 1 := by
    intro he
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (h _ _ he hy ny)
    apply hx
    rw [hk, ← hi]
    exact ((Commute.refl y).pow_left p).zpow_left _
  have ox := square_order (op x hx) nx pg
  have cm : centralizer ({x} : Set G) ≤ zpowers x := by
    intro t ht
    have c := mem_centralizer_singleton_iff.mp ht
    apply aligned h _ (op x hx) nx c.symm
    by_cases m : t ∈ d.ker
    · by_cases e : t ^ p = 1
      · rw [e,one_pow]
      obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (contains h pg hy e ((hk t).mp m))
      exfalso
      apply hx
      rw [hk, ← hi]
      exact c.symm.zpow_right _
    · exact op t m
  have sm := (hlo x).trans (Nat.mul_le_mul_left _ (card_le_of_le cm))
  rw [Nat.card_zpowers,ox,hn,← pow_add,Nat.pow_le_pow_iff_right hp.out.one_lt] at sm
  have lim (a : G) : orderOf a ≤ p^2 := by
    obtain ⟨i,hi⟩ := IsPGroup.iff_orderOf.mp pg a
    have l := hhi a
    rw [hi, ← pow_mul, hn, ← pow_succ', Nat.pow_le_pow_iff_right hp.out.one_lt] at l
    rw [hi,Nat.pow_le_pow_iff_right hp.out.one_lt]
    omega
  have kle : d.ker ≤ zpowers y := by
    intro t ht
    apply aligned h _ hy ny ((hk _).mp ht).symm
    obtain ⟨i,hi⟩ := IsPGroup.iff_orderOf.mp pg t
    have e := lim t
    rw [hi,Nat.pow_le_pow_iff_right hp.out.one_lt] at e
    rw [← pow_mul, ← sq]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hi]
    exact pow_dvd_pow p e
  have b := d.ker.card_mul_index.symm
  rw [index_ker] at b
  have ub := b.trans_le (Nat.mul_le_mul (card_le_of_le kle) hr)
  rw [Nat.card_zpowers,oy,hn,← pow_succ,Nat.pow_le_pow_iff_right hp.out.one_lt] at ub
  have lb := hhi y
  rw [oy, ← pow_mul, hn, ← pow_succ', Nat.pow_le_pow_iff_right hp.out.one_lt] at lb
  exact ⟨1,by omega⟩

end CD
