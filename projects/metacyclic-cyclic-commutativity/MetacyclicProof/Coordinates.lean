module
public import MetacyclicProof.Rows

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] [Finite Q] (f : G →* Q) {c : Q}

theorem align_rows [IsCyclic Q] [IsCyclic f.ker] (hc : orderOf c = Nat.card Q)
    (z w : Row f c) :
    Match f z.2.val w.2.val
      (z.2.val ^ (z.1.val / Nat.gcd z.1.val w.1.val))
      (w.2.val ^ (w.1.val / Nat.gcd z.1.val w.1.val)) := by
  let d := Nat.gcd z.1.val w.1.val
  have h1 := (Nat.mem_divisors.mp z.1.property).1
  have h2 := (Nat.mem_divisors.mp w.1.property).1
  have hd : d ∣ Nat.card Q := (Nat.gcd_dvd_left _ _).trans h1
  let D : Div Q := ⟨d,Nat.mem_divisors.mpr ⟨hd,Nat.card_pos.ne'⟩⟩
  have aux (a : Div Q) (ha : d ∣ a.val) : hub c a ^ (a.val / d) = hub c D := by
    unfold hub
    rw [← pow_mul]
    congr 1
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hd Nat.card_pos)
    change Nat.card Q / a.val * (a.val / d) * d = Nat.card Q / d * d
    rw [mul_assoc,Nat.div_mul_cancel ha,Nat.div_mul_cancel hd,
      Nat.div_mul_cancel (Nat.mem_divisors.mp a.property).1]
  rw [← aligned_iff,aligned,z.2.property,w.2.property,hub_order hc,hub_order hc]
  change hub c z.1 ^ (z.1.val / d) = hub c w.1 ^ (w.1.val / d) ∧
    orderOf (hub c z.1 ^ (z.1.val / d)) = d
  rw [aux _ (Nat.gcd_dvd_left _ _),aux w.1 (Nat.gcd_dvd_right _ _),hub_order hc]
  exact ⟨rfl,rfl⟩

def coordinates (a b : G) (ha : a ∈ f.ker) (ha' : orderOf a = Nat.card f.ker)
    (hb : f b = c) (d : Div Q) :
    Fin (Nat.card f.ker) ≃ {x : G // f x = hub c d} :=
  Equiv.ofBijective (fun i => ⟨a^i.val * b^(Nat.card Q / d.val), by
    rw [map_mul,map_pow,map_pow,hb,MonoidHom.mem_ker.mp ha,one_pow,one_mul];rfl⟩) (by
    constructor
    · intro i j e
      have h : a^i.val * b^(Nat.card Q / d.val) = a^j.val * b^(Nat.card Q / d.val) :=
        congrArg Subtype.val e
      have hh := pow_eq_pow_iff_modEq.mp (mul_right_cancel h)
      rw [ha'] at hh
      exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
    · rintro ⟨x,hx⟩
      have he : zpowers a = f.ker := eq_of_le_of_card_ge (zpowers_le.mpr ha)
        (by rw [Nat.card_zpowers,ha'])
      have hu : x / b^(Nat.card Q / d.val) ∈ zpowers a := by
        rw [he,MonoidHom.mem_ker,map_div,hx,map_pow,hb,hub,div_self']
      obtain ⟨i,hi,h⟩ := finitePower hu (orderOf_pos _)
      rw [ha'] at hi
      exact ⟨⟨i,hi⟩,Subtype.ext ((eq_div_iff_mul_eq').mp h)⟩)

end
end MetaCsd
