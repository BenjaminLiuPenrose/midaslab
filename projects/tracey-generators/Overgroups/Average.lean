module

public import Mathlib

@[expose] public section

/-!
# Conjugating complements by averaging

If the normal factor is an abelian p-group, the index of the intersection
of two complements in either one plays the role of the averaging denominator.
No assumption on the order of the complements themselves is needed.
-/

namespace Overgroups

open Subgroup
open scoped IsMulCommutative

private theorem affine_mean {X A : Type} [Finite X] [CommGroup A]
    {p : ℕ} (hp : p.Prime) (hn : IsPGroup p A) (hc : ¬ p ∣ Nat.card X) (f : X → A) :
    ∃ b : A, ∀ (σ : Equiv.Perm X) (α : MulAut A) (c : A),
      (∀ x : X, f (σ x) = α (f x) * c) → α b * c = b := by
  classical
  let := Fintype.ofFinite X
  let E := hn.powEquiv (hp.coprime_iff_not_dvd.mpr hc)
  obtain ⟨b, hb⟩ := E.surjective (∏ x, f x)
  change b ^ Nat.card X = ∏ x, f x at hb
  refine ⟨b, ?_⟩
  intro σ α c h
  apply E.injective
  change (α b * c) ^ Nat.card X = b ^ Nat.card X
  rw [mul_pow, ← map_pow, hb, map_prod]
  calc
    _ = ∏ x, (α (f x) * c) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Nat.card_eq_fintype_card]
    _ = ∏ x, f (σ x) := Finset.prod_congr rfl (fun x _ => (h x).symm)
    _ = _ := Equiv.prod_comp σ f

variable {G : Type} [Group G] {N M M' : Subgroup G}

/-- The N-coordinate in the unique decomposition g = n m'. -/
private noncomputable def coord (h' : N.IsComplement' M') : G → N := h'.toLeftFun

private theorem coord_eq (h' : N.IsComplement' M') {x y : G} (h : x⁻¹ * y ∈ M') :
    coord h' x = coord h' y :=
  congrArg h'.leftQuotientEquiv (QuotientGroup.eq.mpr h)

private theorem coord_self (h' : N.IsComplement' M') (n : N) : coord h' n = n :=
  h'.leftQuotientEquiv.apply_symm_apply n

private theorem coord_mul [N.Normal] (h' : N.IsComplement' M') (x y : G) :
    coord h' (x * y) = MulAut.conjNormal x (coord h' y) * coord h' x := by
  let t := MulAut.conjNormal x (coord h' y) * coord h' x
  refine (coord_eq h' (x := (t : G)) (y := x * y) ?_).symm.trans (coord_self h' t)
  have he : (t : G)⁻¹ * (x * y) =
      ((coord h' x : G)⁻¹ * x) * ((coord h' y : G)⁻¹ * y) := by
    simp only [t, Subgroup.coe_mul, MulAut.conjNormal_apply]
    group
  rw [he]
  exact M'.mul_mem (h'.inv_toLeftFun_mul_mem x) (h'.inv_toLeftFun_mul_mem y)

variable [Finite G]

private theorem averaged_element [N.Normal] [IsMulCommutative N]
    {p : ℕ} (hp : p.Prime) (hn : IsPGroup p N) (h' : N.IsComplement' M')
    (hc : ¬ p ∣ (M ⊓ M').relIndex M) :
    ∃ b : N, ∀ x ∈ M, (b : G)⁻¹ * x * (b : G) ∈ M' := by
  let X := M ⧸ M'.subgroupOf M
  rw [Subgroup.inf_relIndex_left] at hc
  have hc' : ¬ p ∣ Nat.card X := hc
  let f : X → N := fun q => coord h' ((Quotient.out q : M) : G)
  have hmk (m : M) : f (QuotientGroup.mk m) = coord h' (m : G) := by
    apply coord_eq
    have hq := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk m : X))
    exact Subgroup.mem_subgroupOf.mp hq
  obtain ⟨b, hb⟩ := affine_mean hp hn hc' f
  refine ⟨b, ?_⟩
  intro x hx
  have he : MulAut.conjNormal x b * coord h' x = b := by
    apply hb (MulAction.toPerm (⟨x, hx⟩ : M))
    intro q
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    change f (QuotientGroup.mk ((⟨x, hx⟩ : M) * m)) =
      MulAut.conjNormal x (f (QuotientGroup.mk m)) * coord h' x
    rw [hmk, hmk]
    exact coord_mul h' x m
  have hf : coord h' (x * (b : G)) = b := by rw [coord_mul, coord_self, he]
  have hm : (coord h' (x * (b : G)) : G)⁻¹ * (x * (b : G)) ∈ M' :=
    h'.inv_toLeftFun_mul_mem _
  rwa [hf, ← mul_assoc] at hm

/-- Two complements of an abelian normal p-subgroup are conjugate by an
element of that subgroup if their intersection has index prime to p. -/
theorem complement_eq (N M M' : Subgroup G) [N.Normal] [IsMulCommutative N]
    {p : ℕ} (hp : p.Prime) (hn : IsPGroup p N) (h : N.IsComplement' M)
    (h' : N.IsComplement' M') (hc : ¬ p ∣ (M ⊓ M').relIndex M) :
    ∃ n : N, ∀ x : G, x ∈ M' ↔ (n : G)⁻¹ * x * (n : G) ∈ M := by
  obtain ⟨b, hb⟩ := averaged_element hp hn h' hc
  let n := b⁻¹
  let e := MulAut.conj (n : G)
  have hle : M.map e.toMonoidHom ≤ M' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    change (b : G)⁻¹ * x * ((b : G)⁻¹)⁻¹ ∈ M'
    rw [inv_inv]
    exact hb x hx
  have hcard : Nat.card M' ≤ Nat.card (M.map e.toMonoidHom) := by
    rw [Subgroup.card_map_of_injective e.injective, ← h'.symm.index_eq_card, h.symm.index_eq_card]
  have he := Subgroup.eq_of_le_of_card_ge hle hcard
  refine ⟨n, ?_⟩
  intro x
  rw [← he, Subgroup.mem_map_equiv]
  exact Iff.rfl

end Overgroups
