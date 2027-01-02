module
public import DensityProof.Affine

@[expose] public section
noncomputable section
namespace OrderDensity
open scoped Classical
open Finset Filter Topology

open SemidirectProduct Multiplicative

structure Block (n p : ℕ) (H : Type) [Group H] (D : H → Prop) (q : ℕ) : Prop where
  size : Nat.card H = q * n
  many : 2 ≤ q
  rare : Nat.card {y // D y} = q - 1
  outside : ∀ y, ¬ D y → orderOf y ∣ n
  inside : ∀ y, D y → orderOf y = p

theorem make_block {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hco : p.Coprime n) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H) (D : H → Prop) (q : ℕ), Block n p H D q := by
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p n.totient
  let q := p ^ n.totient
  have hq : Nat.card K = q := GaloisField.card p _ (Nat.totient_pos.mpr hn).ne'
  have hq2 : 1 < q := one_lt_pow₀ hp.one_lt (Nat.totient_pos.mpr hn).ne'
  have hd : n ∣ Nat.card Kˣ := by
    rw [Nat.card_units,hq]
    exact (Nat.modEq_iff_dvd' hq2.le).mp (Nat.ModEq.pow_totient hco).symm
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  let U := Subgroup.zpowers (u ^ (orderOf u / n))
  have hU : Nat.card U = n := by
    unfold U
    rw [Nat.card_zpowers]
    exact orderOf_pow_orderOf_div (by rw [hu]; exact Nat.card_pos.ne') (by rwa [hu])
  let H := Aff U
  let D := fun y : H => y.right = 1 ∧ y.left ≠ 1
  let : Fintype (Multiplicative K) := Fintype.ofFinite _
  let : Fintype U := Fintype.ofFinite _
  let : Fintype H := Fintype.ofEquiv (Multiplicative K × U) equivProd.symm
  have hK : Nat.card (Multiplicative K) = q :=
    (Nat.card_congr (Multiplicative.toAdd (α := K))).trans hq
  refine ⟨H,inferInstance,inferInstance,D,q,?_,hq2,?_,?_,?_⟩
  · exact (SemidirectProduct.card (φ := act U)).trans (by rw [hK,hU])
  · let e : {y : H // D y} ≃ {x : Multiplicative K // x ≠ 1} :=
      { toFun := fun y => ⟨y.val.left,y.property.2⟩
        invFun := fun x => ⟨inl x.val,rfl,x.property⟩
        left_inv := fun y => Subtype.ext (SemidirectProduct.ext rfl y.property.1.symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,← hK]
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  · intro y hy
    by_cases h : y.right = 1
    · have he : y = 1 := SemidirectProduct.ext (Classical.byContradiction fun h' => hy ⟨h,h'⟩) h
      simp [he]
    · exact (off_kernel y h).trans hU.dvd
  · intro y hy
    exact translation y hy.1 hy.2

end OrderDensity
end
