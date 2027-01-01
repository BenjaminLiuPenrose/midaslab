module

public import GapProof.TwoGood

@[expose] public section

namespace Gap.Two

open Subgroup Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] {U M H : Subgroup G}

theorem order_pow (h : IsPGroup 2 U) {a : G} (ha : a ∈ U) : ∃ n : ℕ, orderOf a = 2^n := by
  obtain ⟨n,hn⟩ := h.exists_orderOf_eq_pow ⟨a,ha⟩
  rw [orderOf_mk] at hn
  exact ⟨n,hn⟩

variable [Finite G]

theorem order_sub {x y : G} (hy : y ∈ zpowers x) : orderOf y ≤ orderOf x := by
  have := card_le_of_le (zpowers_le.mpr hy)
  simpa only [Nat.card_zpowers] using this

theorem order_drop (h : IsPGroup 2 U) {a x : G} (hx : x ∈ U)
    (ha : a ∈ zpowers x) (hm : a ∈ M) (hc : ¬ zpowers x ≤ M) {n : ℕ}
    (hn : orderOf x ≤ 2^(n+1)) : orderOf a ≤ 2^n := by
  obtain ⟨k,hk⟩ := order_pow h (zpowers_le.mpr hx ha)
  have lt : orderOf a < orderOf x := by
    by_contra! ge
    have e : zpowers a = zpowers x := eq_of_le_of_card_ge (zpowers_le.mpr ha)
      (by simpa only [Nat.card_zpowers] using ge)
    exact hc (e ▸ zpowers_le.mpr hm)
  rw [hk] at lt ⊢
  have t := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt.trans_le hn)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem order_bound (h : IsPGroup 2 U) (hg : AllGood U) (n : ℕ) {x y : G}
    (hx : x ∈ U) (hy : y ∈ U) (h1 : orderOf x ≤ 2^n) (h2 : orderOf y ≤ 2^n) :
    orderOf (x*y) ≤ 2^n := by
  induction n generalizing x y with
  | zero =>
    have a : x = 1 := orderOf_eq_one_iff.mp (le_antisymm h1 (orderOf_pos x))
    have b : y = 1 := orderOf_eq_one_iff.mp (le_antisymm h2 (orderOf_pos y))
    simp [a,b]
  | succ n ih =>
    by_cases ha : zpowers x ≤ zpowers y
    · exact (order_sub ((zpowers y).mul_mem (zpowers_le.mp ha) (mem_zpowers y))).trans h2
    by_cases hb : zpowers y ≤ zpowers x
    · exact (order_sub ((zpowers x).mul_mem (mem_zpowers x) (zpowers_le.mp hb))).trans h1
    have sub := sup_le (zpowers_le.mpr hx) (zpowers_le.mpr hy)
    obtain ⟨M,L,hm,hl,xM,yL,yM,xL,_,_⟩ := incomparable_halves (h.to_le sub) ha hb
    have xy := mul_mem_sup (mem_zpowers x) (mem_zpowers y)
    have hp : Perm (zpowers x) (zpowers y) :=
      hg _ (zpowers_le.mpr hx) (isCyclic_zpowers x) _ (isCyclic_zpowers y)
    have zz := (zpowers x ⊔ zpowers y : Subgroup G).pow_mem xy 2
    obtain ⟨a,ax,b,by',e⟩ := perm_decompose hp zz
    have am := xM ax
    have bl := yL by'
    have bm : b ∈ M := by
      rw [← M.mul_mem_cancel_left am,e,pow_two,hm.mul xy xy]
    have al : a ∈ L := by
      rw [← L.mul_mem_cancel_right bl,e,pow_two,hl.mul xy xy]
    have z := ih (zpowers_le.mpr hx ax) (zpowers_le.mpr hy by')
      (order_drop h hx ax al xL h1) (order_drop h hy by' bm yM h2)
    rw [e] at z
    have dv : orderOf (x*y) ∣ 2 * orderOf ((x*y)^2) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
    rw [pow_succ]
    exact (Nat.le_of_dvd (by have := orderOf_pos ((x*y)^2); omega) dv).trans (by omega)

/-- Each cyclic subgroup receives total weight one from its generators. -/
noncomputable def contribution (g : G) : ℚ := 1 / (Nat.totient (orderOf g) : ℚ)

theorem contribution_le (h : IsPGroup 2 U) (hg : AllGood U)
    {u v : G} (hu : u ∈ U) (hv : v ∈ U) (hle : orderOf u ≤ orderOf (u*v)) :
    contribution (u*v) ≤ contribution v := by
  have huv := U.mul_mem hu hv
  obtain ⟨n,hn⟩ := order_pow h huv
  have b := order_bound h hg n (U.inv_mem hu) huv (by rwa [orderOf_inv,← hn]) hn.le
  rw [inv_mul_cancel_left] at b
  obtain ⟨k,hk⟩ := order_pow h hv
  rw [hk] at b
  have dvd : orderOf v ∣ orderOf (u*v) := by
    rw [hk,hn]
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b)
  have pos := Nat.totient_pos.mpr (orderOf_pos v)
  have le := Nat.le_of_dvd (Nat.totient_pos.mpr (orderOf_pos (u*v))) (Nat.totient_dvd_of_dvd dvd)
  exact one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)

theorem contribution_lt {u : G} (h : u^2 ≠ 1) : contribution u < contribution (1 : G) := by
  have ne : (orderOf u).totient ≠ 1 := by
    rw [ne_eq,Nat.totient_eq_one_iff]
    rintro (a | a)
    · exact h (by simp [orderOf_eq_one_iff.mp a])
    · exact h (by simpa only [a] using pow_orderOf_eq_one u)
  have lt : 1 < (orderOf u).totient := by
    have := Nat.totient_pos.mpr (orderOf_pos u)
    omega
  simp only [contribution,orderOf_one,Nat.totient_one,Nat.cast_one]
  exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast lt)

end Gap.Two
