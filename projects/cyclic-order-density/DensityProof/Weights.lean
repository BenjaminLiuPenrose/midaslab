module
public import Mathlib

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

variable {G : Type} [Group G] [Finite G]

abbrev Cyc (G : Type*) [Group G] := {H : Subgroup G // IsCyclic H}


def gen (x : G) : Cyc G := ⟨Subgroup.zpowers x,Subgroup.isCyclic_zpowers _⟩

omit [Finite G] in
theorem gen_order (H : Cyc G) (x : G) (hx : gen x = H) :
    orderOf x = Nat.card H.val := by
  rw [← hx,← Nat.card_zpowers]
  rfl

theorem fibre (H : Cyc G) :
    Nat.card {x : G // gen x = H} = (Nat.card H.val).totient := by
  let D := H.val
  let := Fintype.ofFinite D
  have hi : IsCyclic D := H.property
  let f : {x : G // gen x = H} → {x : D // orderOf x = Nat.card D} := fun x =>
    ⟨⟨x.val,(congrArg Subtype.val x.property).le (Subgroup.mem_zpowers _)⟩,
      by rw [← Subgroup.orderOf_coe]; exact gen_order H _ x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (congrArg (fun a : {x : D // orderOf x = Nat.card D} => a.val.val) e)
    · intro y
      have he : gen y.val.val = H := by
        apply Subtype.ext
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem y.val.property)
        rw [Nat.card_zpowers,Subgroup.orderOf_coe,y.property]
      exact ⟨⟨_,he⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  change Nat.card {x : D // orderOf x = Nat.card D} = (Nat.card D).totient
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient dvd_rfl


def beta (n : ℕ) (G : Type) [Group G] : ℝ :=
  (Nat.card {H : Cyc G // Nat.card H.val = 1 ∨ Nat.card H.val = n} : ℝ) / Nat.card (Cyc G)

def values (n : ℕ) : Set ℝ :=
  {x | ∃ (G : Type) (_ : Group G) (_ : Finite G), x = beta n G}

def weight (k : ℕ) : ℝ := (k.totient : ℝ)⁻¹
def hit (n k : ℕ) : ℝ := if k = 1 ∨ k = n then weight k else 0

omit [Finite G] in
theorem weighted [Fintype G] (f : ℕ → ℝ) :
    ∑ x : G, f (orderOf x) * weight (orderOf x) =
      ∑ H : Cyc G, f (Nat.card H.val) := by
  rw [← Fintype.sum_fiberwise gen]
  refine sum_congr rfl fun H _ => ?_
  have hf (x : {x : G // gen x = H}) : orderOf x.val = Nat.card H.val :=
    gen_order H _ x.property
  simp only [hf,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,fibre,weight]
  rw [mul_left_comm,mul_inv_cancel₀ (by exact_mod_cast (Nat.totient_pos.mpr Nat.card_pos).ne'),
    mul_one]

omit [Finite G] in
theorem beta_eq [Fintype G] (n : ℕ) : beta n G =
    (∑ x : G, hit n (orderOf x)) / (∑ x : G, weight (orderOf x)) := by
  have hd := weighted (G := G) (fun _ => 1)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at hd
  have hu := weighted (G := G) (fun k => if k = 1 ∨ k = n then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at hu
  unfold beta hit
  rw [hd,hu]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem beta_range (n : ℕ) (G : Type) [Group G] [Finite G] :
    beta n G ∈ Set.Icc (0 : ℝ) 1 := by
  let : Nonempty (Cyc G) := ⟨gen 1⟩
  unfold beta
  refine ⟨by positivity,(div_le_one (by exact_mod_cast (Nat.card_pos (α := Cyc G)))).mpr ?_⟩
  exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

end OrderDensity
end
