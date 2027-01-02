module

public import MeasureProof.Heisenberg

@[expose] public section
open Subgroup

namespace CD

namespace Heis
variable {p d : ℕ} [hp : Fact p.Prime]

def shadow (H : Subgroup (Heis p d)) : Submodule (ZMod p) (Plane p d) :=
  AddSubgroup.toZModSubmodule p (AddSubgroup.toSubgroup.symm (H.map pr))

def ms (V : Submodule (ZMod p) (Plane p d)) : Subgroup (Multiplicative (Plane p d)) :=
  AddSubgroup.toSubgroup V.toAddSubgroup

lemma perp (H : Subgroup (Heis p d)) :
    centralizer (H : Set (Heis p d)) = (ms (form.orthogonal (shadow H))).comap pr := by
  ext a
  rw [mem_centralizer_iff]
  change (∀ b ∈ H, b*a = a*b) ↔ a.v ∈ form.orthogonal (shadow H)
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h x hx
    change Multiplicative.ofAdd x ∈ H.map pr at hx
    obtain ⟨b,hb,e⟩ := hx
    have he : b.v = x := congrArg Multiplicative.toAdd e
    rw [← he]
    exact (comm b a).mp (h b hb)
  · intro h b hb
    exact (comm b a).mpr (h b.v (show pr b ∈ H.map pr from ⟨b,hb,rfl⟩))

lemma product (V : Submodule (ZMod p) (Plane p d)) :
    Nat.card V * Nat.card (form.orthogonal V) = Nat.card (Plane p d) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := form.orthogonal V),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Plane p d),
    LinearMap.BilinForm.finrank_orthogonal nd,← pow_add,
    Nat.add_sub_of_le (Submodule.finrank_le V)]

lemma formula (H : Subgroup (Heis p d)) :
    measure H = Nat.card (H ⊓ pr.ker : Subgroup (Heis p d)) * Nat.card (Heis p d) := by
  rw [measure, card_image pr H,perp,card_preimage onto,ksize,Nat.card_congr coords,
    Nat.card_prod,Nat.card_zmod]
  change _ * Nat.card (shadow H) * (p * Nat.card (form.orthogonal (shadow H))) =
    _ * (Nat.card (Plane p d) * p)
  rw [← product (shadow H)]
  ring

theorem example_two : Two (Heis p d) := by
  have lt := Nat.mul_lt_mul_of_pos_right hp.out.one_lt (Nat.card_pos (α := Heis p d))
  rw [one_mul] at lt
  apply (two_iff lt.ne _ _).mpr
  · intro H
    have dv := card_dvd_of_le
      (show (H ⊓ pr.ker : Subgroup (Heis p d)) ≤ pr.ker from inf_le_right)
    rw [ksize] at dv
    rw [formula]
    rcases (Nat.dvd_prime hp.out).mp dv with e|e <;> simp only [e,one_mul,true_or,or_true]
  · exact ⟨⊥,by rw [formula,bot_inf_eq,card_bot,one_mul]⟩
  · exact ⟨pr.ker,by rw [formula,inf_idem,ksize]⟩
end Heis
end CD
