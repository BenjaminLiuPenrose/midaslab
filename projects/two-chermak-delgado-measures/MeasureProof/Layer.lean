module

public import MeasureProof.Roots

@[expose] public section
open Subgroup

namespace CD

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]


variable [Finite G]

omit [Finite G] in
lemma square_order {x : G} (hx : (x ^ p) ^ p = 1) (hne : x ^ p ≠ 1)
    (pg : IsPGroup p G) : orderOf x = p^2 := by
  obtain ⟨i,hi⟩ := IsPGroup.iff_orderOf.mp pg x
  have hle := Nat.le_of_dvd (show 0 < p^2 from pow_pos hp.out.pos _)
    (orderOf_dvd_of_pow_eq_one (x := x) (by rw [sq, pow_mul, hx]))
  rw [hi, Nat.pow_le_pow_iff_right hp.out.one_lt] at hle
  interval_cases i
  · simp [orderOf_eq_one_iff] at hi
    simp [hi] at hne
  · rw [pow_one] at hi
    exact (hne (hi ▸ pow_orderOf_eq_one x)).elim
  · exact hi

lemma layer (pg : IsPGroup p G) (h : Roots G p) (large : p < Nat.card G) :
    ∃ y : G, (y ^ p) ^ p = 1 ∧ y ^ p ≠ 1 ∧
    ∃ d : G →* G, Nat.card d.range ≤ p ∧
      (∀ t, t ∈ d.ker ↔ Commute t y) ∧ ∀ t : G, t^p ∈ d.ker := by
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp (fun hs => by
    have hc : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩
    have := hp.out.one_lt
    omega)
  obtain ⟨z,hz,ho⟩ := central_prime pg
  let P := zpowers z
  have pc : P ≤ center G := zpowers_le.mpr hz
  have pn := normal_of_le_center pc
  have cp : Nat.card P = p := (Nat.card_zpowers _).trans ho
  have : Nontrivial (G ⧸ P) := not_subsingleton_iff_nontrivial.mp (fun hs => by
    have e := P.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩, one_mul, cp] at e
    exact large.ne e.symm)
  obtain ⟨u,hu,eu⟩ := central_prime (pg.to_quotient P)
  let f := QuotientGroup.mk' P
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective P u
  have hf (a : G) : f a = 1 ↔ a ∈ P := QuotientGroup.eq_one_iff a
  have mp (a : G) (ha : a ∈ P) : a ^ p = 1 := by
    rw [← cp]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨a,ha⟩ : P)))
  have hy : y ^ p ∈ P := by
    rw [← hf, map_pow, ← eu]
    exact pow_orderOf_eq_one _
  have my : y ∉ P := fun a => by
    change orderOf (f y) = p at eu
    rw [(hf _).mpr a, orderOf_one] at eu
    exact hp.out.ne_one eu.symm
  let g (t : G) := t * y * t⁻¹ * y⁻¹
  have mg (t : G) : g t ∈ P := by
    rw [← hf]
    simp only [g,map_mul,map_inv]
    change f y ∈ center _ at hu
    rw [mem_center_iff.mp hu (f t)]
    group
  let d : G →* G := {
    toFun := g
    map_one' := by simp [g]
    map_mul' := by
      intro a b
      have e := mem_center_iff.mp (pc (mg b)) a
      calc
        g (a*b) = a * g b * a⁻¹ * g a := by simp only [g]; group
        _ = g b * g a := by rw [e, mul_inv_cancel_right]
        _ = g a * g b := (mem_center_iff.mp (pc (mg b)) _).symm }
  refine ⟨y,mp _ hy,fun e => my (h y z e (mp z (mem_zpowers _))
    (by intro r; rw [r,orderOf_one] at ho; exact hp.out.ne_one ho.symm)),d,?_,?_,?_⟩
  · rw [← cp]
    exact card_le_of_le (show d.range ≤ P by rintro _ ⟨t,rfl⟩; exact mg t)
  · intro t
    rw [MonoidHom.mem_ker]
    change t * y * t⁻¹ * y⁻¹ = 1 ↔ t * y = y * t
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  · intro t
    rw [MonoidHom.mem_ker, map_pow]
    exact mp _ (mg t)

end CD
