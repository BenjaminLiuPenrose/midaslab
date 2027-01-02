module
public import CoverProof.Digits

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


def forced (G : Type*) [Group G] (r : ℕ) := Subgroup.closure
  {y : G | ∃ (z : G) (p D : ℕ), p.Prime ∧ z^(p^D) = 1 ∧ y = z^(p^((r-2)/(p-1)))}

omit [Finite G] in
theorem digit_bound (hn : ∀ H : Subgroup G, H.Normal)
    {s : Finset (Subgroup G)} (hs : Covers s)
    {H : Subgroup G} (hh : H ∈ s) {x : G} (hx : x ∈ H)
    (priv : ∀ R ∈ s, x ∈ R → R = H)
    {p D m : ℕ} (hp : p.Prime) {z : G} (hz : z^(p^D) = 1)
    (bad : z^(p^m) ∉ H) :
    (m+1)*(p-1)+2 ≤ s.card := by
  let I := Fin (m+1) × Fin (p-1)
  let a (u : I) := (z^(p^u.1.val))^(u.2.val+1)
  have ha (u : I) : a u ∉ H := by
    let q := QuotientGroup.mk' H
    have hq (y : G) : q y = 1 ↔ y ∈ H := QuotientGroup.eq_one_iff _
    have hz' : (q z)^(p^D) = 1 := by rw [← map_pow,hz,map_one]
    have hne (i : ℕ) (hi : i < m+1) : (q z)^(p^i) ≠ 1 := by
      intro he
      apply bad
      apply (hq _).mp
      obtain ⟨t,ht⟩ := Nat.pow_dvd_pow p (Nat.le_of_lt_succ hi)
      rw [map_pow,ht,pow_mul,he,one_pow]
    intro h
    have he := (hq _).mpr h
    unfold a at he
    rw [map_pow,map_pow] at he
    exact digit_injective hp hz' hne u he
  obtain ⟨J,hJ,hzJ⟩ := hs z
  have hJH : J ≠ H := by
    rintro rfl
    exact bad (J.pow_mem hzJ _)
  choose f hf he using (fun u : I => hs (x*a u))
  have ho (u : I) : x ∉ f u := by
    intro h
    have hm : a u ∈ f u := by simpa using (f u).mul_mem ((f u).inv_mem h) (he u)
    rw [priv _ (hf u) h] at hm
    exact ha u hm
  have hj (u : I) : f u ≠ J := by
    intro h
    have hm : a u ∈ f u := by rw [h]; exact J.pow_mem (J.pow_mem hzJ _) _
    exact ho u (by simpa using (f u).mul_mem (he u) ((f u).inv_mem hm))
  have inj : Function.Injective f := by
    intro u v huv
    let q := QuotientGroup.mk' (f u)
    have qeq (y : G) : q y = 1 ↔ y ∈ f u := QuotientGroup.eq_one_iff _
    have h1 := (qeq _).mpr (he u)
    have h2 := (qeq (x*a v)).mpr (huv.symm ▸ he v)
    have h3 : q (a u) = q (a v) := by
      apply mul_left_cancel (a := q x)
      rw [← map_mul,← map_mul,h1,h2]
    have h4 : q (a u) ≠ 1 := by
      intro h
      rw [map_mul,h,mul_one] at h1
      exact ho u ((qeq _).mp h1)
    simp only [a,map_pow] at h3 h4
    exact digit_unique hp (z := q z) (D := D) (by rw [← map_pow,hz,map_one]) h3 h4
  have sub : univ.image f ⊆ (s.erase H).erase J := by
    intro R hR
    obtain ⟨u,_,rfl⟩ := mem_image.mp hR
    exact mem_erase.mpr ⟨hj u,mem_erase.mpr ⟨fun e => ho u (e.symm ▸ hx),hf u⟩⟩
  have hm := card_le_card sub
  have hj' : J ∈ s.erase H := mem_erase.mpr ⟨hJH,hJ⟩
  rw [card_image_of_injective _ inj,card_univ,card_erase_of_mem hj',card_erase_of_mem hh] at hm
  simp only [I,Fintype.card_prod,Fintype.card_fin] at hm
  have := card_pos.mpr (show (s.erase H).Nonempty from ⟨J,hj'⟩)
  rw [card_erase_of_mem hh] at this
  omega

omit [Finite G] in
theorem essential (hn : ∀ H : Subgroup G, H.Normal)
    {s : Finset (Subgroup G)} (hs : Covers s)
    {H : Subgroup G} (hh : H ∈ s) {x : G} (hx : x ∈ H)
    (priv : ∀ R ∈ s, x ∈ R → R = H) {r : ℕ} (hr : s.card ≤ r) : forced G r ≤ H := by
  rw [forced,Subgroup.closure_le]
  rintro _ ⟨z,p,D,hp,hz,rfl⟩
  by_contra bad
  have h := (digit_bound hn hs hh hx priv hp hz bad).trans hr
  have hp' : 0 < p-1 := by have := hp.two_le; omega
  have h' := Nat.lt_mul_div_succ (r-2) hp'
  rw [mul_comm] at h'
  omega

end
end SubCovers
