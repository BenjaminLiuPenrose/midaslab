module

public import Overgroups.CrownStep
public import Overgroups.PrimeBudget

@[expose] public section

/-!
# A bound on the number of coordinates in a crown

In a crown of length r+1, reserving the last coordinate gives a proper
diagonal supplement for each of the first r axes. Hence each axis consumes
a prime divisor of the degree from the support of the order of N.
-/

namespace Overgroups
open Subgroup

/-- A realization of G as r+1 copies of L with common image modulo N. -/
structure Crown (G : Type) [Group G] {L : Type} [Group L] (N : Subgroup L) (r : ℕ) where
  proj : ℕ → G →* L
  sep : ∀ x y, (∀ i, i ≤ r → proj i x = proj i y) → x = y
  compatible : ∀ g i, i ≤ r → ∀ j, j ≤ r → proj i g * (proj j g)⁻¹ ∈ N
  full : ∀ f : ℕ → L, (∀ i, i ≤ r → ∀ j, j ≤ r → f i * (f j)⁻¹ ∈ N) →
    ∃ x, ∀ i, i ≤ r → proj i x = f i

namespace Crown

variable {G L : Type} [Group G] [Group L] {N : Subgroup L} {r : ℕ} (c : Crown G N r)

/-- The subgroup trivial on all the specified coordinates. -/
private def vanish (S : ℕ → Prop) : Subgroup G :=
  ⨅ j : {j : ℕ // j ≤ r ∧ S j}, (c.proj j).ker

private instance (S : ℕ → Prop) : (c.vanish S).Normal := by
  unfold vanish
  exact normal_iInf_normal fun _ => inferInstance

private theorem mem_vanish {S : ℕ → Prop} {x : G} :
    x ∈ c.vanish S ↔ ∀ j, j ≤ r → S j → c.proj j x = 1 := by
  rw [vanish, mem_iInf]
  exact ⟨fun h j hj hs => h ⟨j,hj,hs⟩, fun h j => h j j.property.1 j.property.2⟩

private abbrev initial (i : ℕ) := c.vanish (i ≤ ·)
private abbrev axis (i : ℕ) := c.vanish (· ≠ i)

private theorem initial_zero : c.initial 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply mem_bot.mpr
  apply c.sep
  intro j hj
  rw [map_one]
  exact (c.mem_vanish.mp hx) j hj (Nat.zero_le _)

private theorem axis_lift {i : ℕ} (hi : i ≤ r) {n : L} (hn : n ∈ N) :
    ∃ x ∈ c.axis i, c.proj i x = n := by
  let f (j : ℕ) := if j = i then n else 1
  have hf (j : ℕ) : f j ∈ N := by
    unfold f
    split
    · exact hn
    · exact N.one_mem
  obtain ⟨x,hx⟩ := c.full f fun j _ k _ => N.mul_mem (hf j) (N.inv_mem (hf k))
  refine ⟨x, c.mem_vanish.mpr ?_, by simp [hx i hi, f]⟩
  intro j hj hji
  rw [hx j hj]
  exact ite_eq_right hji

private theorem card_axis {i : ℕ} (hi : i < r) : Nat.card (c.axis i) = Nat.card N := by
  have hm (x : c.axis i) : c.proj i x ∈ N := by
    have h := c.compatible x i hi.le r le_rfl
    rwa [c.mem_vanish.mp x.property r le_rfl hi.ne', inv_one, mul_one] at h
  let f (x : c.axis i) : N := ⟨c.proj i x, hm x⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro x y h
    apply Subtype.ext
    apply c.sep
    intro j hj
    by_cases hji : j = i
    · subst j
      exact congrArg Subtype.val h
    · rw [c.mem_vanish.mp x.property j hj hji, c.mem_vanish.mp y.property j hj hji]
  · intro n
    obtain ⟨x,hx,he⟩ := c.axis_lift hi.le n.property
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩

/-- Correct coordinate i so that it agrees with the last coordinate. -/
private theorem adjust {i : ℕ} (hi : i < r) (g : G) :
    ∃ x ∈ c.axis i, c.proj i (x⁻¹ * g) = c.proj r g := by
  obtain ⟨x,hx,he⟩ := c.axis_lift hi.le (c.compatible g i hi.le r le_rfl)
  exact ⟨x,hx, by simp [he, mul_assoc]⟩

private theorem initial_succ {i : ℕ} (hi : i < r) :
    c.initial (i+1) = c.initial i ⊔ c.axis i := by
  apply le_antisymm
  · intro g hg
    obtain ⟨x,hx,he⟩ := c.adjust hi g
    have hy : x⁻¹ * g ∈ c.initial i := by
      apply c.mem_vanish.mpr
      intro j hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact he.trans (c.mem_vanish.mp hg r le_rfl hi)
      · rw [map_mul, map_inv, c.mem_vanish.mp hx j hj hlt.ne',
          c.mem_vanish.mp hg j hj hlt, inv_one, one_mul]
    simpa using (c.initial i ⊔ c.axis i).mul_mem (mem_sup_right hx) (mem_sup_left hy)
  · apply sup_le
    · intro g hg
      exact c.mem_vanish.mpr fun j hj hij =>
        c.mem_vanish.mp hg j hj (Nat.le_of_succ_le hij)
    · intro g hg
      exact c.mem_vanish.mpr fun j hj hij =>
        c.mem_vanish.mp hg j hj (Nat.ne_of_gt hij)

/-- Identifying coordinates i and r gives the requisite proper supplement. -/
private theorem supplement [Finite L] (hN : 1 < Nat.card N) {i : ℕ} (hi : i < r) :
    ∃ U : Subgroup G, c.initial i ≤ U ∧ U < ⊤ ∧ U ⊔ c.axis i = ⊤ := by
  let U := (c.proj i).eqLocus (c.proj r)
  refine ⟨U, ?_, lt_top_iff_ne_top.mpr ?_, ?_⟩
  · intro g hg
    exact (c.mem_vanish.mp hg i hi.le le_rfl).trans (c.mem_vanish.mp hg r le_rfl hi.le).symm
  · intro hu
    have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp hN
    obtain ⟨n,hn⟩ := exists_ne (1 : N)
    obtain ⟨x,hx,he⟩ := c.axis_lift hi.le n.property
    have hx' : x ∈ U := by rw [hu]; exact mem_top _
    change c.proj i x = c.proj r x at hx'
    exact hn (Subtype.ext (he.symm.trans (hx'.trans (c.mem_vanish.mp hx r le_rfl hi.ne'))))
  · apply top_unique
    intro g _
    obtain ⟨x,hx,he⟩ := c.adjust hi g
    have hy : x⁻¹ * g ∈ U := by
      change c.proj i (x⁻¹ * g) = c.proj r (x⁻¹ * g)
      rw [he, map_mul, map_inv, c.mem_vanish.mp hx r le_rfl hi.ne', inv_one, one_mul]
    simpa using (U ⊔ c.axis i).mul_mem (mem_sup_right hx) (mem_sup_left hy)

end Crown

/-- Each of the first r coordinates contributes a nontrivial factor to the
degree, and its prime divisors all divide s. -/
theorem crown_length {G L : Type} [Group G] [Group L] [Finite G] [Finite L]
    {N : Subgroup L} {s t b r : ℕ} (c : Crown G N r) (hN : 1 < Nat.card N)
    (hs : 0 < s) (hc : Nat.card N = s^t) (H : Subgroup G) (hr : RigidOver ⊥ H)
    (hb : ∀ p, H.index.factorization p ≤ b) :
    r ≤ s.primeFactors.card * b := by
  let f (i : ℕ) := (H ⊔ c.initial i).index
  have hz : f 0 = H.index := by simp [f, c.initial_zero]
  refine prime_budget (t := t) hs f (hz.symm ▸ H.index_pos) (by rw [hz]; exact hb) ?_
  intro i hi
  have step := crown_step H (c.initial i) (c.axis i) hr (c.supplement hN hi)
  rw [c.card_axis hi, hc, ← c.initial_succ hi] at step
  exact step

end Overgroups
