module

public import Mathlib

@[expose] public section

/-!
# Faithful actions of finite abelian groups on squarefree cyclic groups

For each cyclic factor of order d choose a different prime q with d dividing q−1.
The units of the field of order q contain a cyclic subgroup of order d. Their
action on the additive group gives the required coordinate action.
-/

namespace AC

private abbrev Marker (n : ℕ) := Multiplicative (ZMod n)

private theorem marker_card (n : ℕ) : Nat.card (Marker n) = n :=
  (Nat.card_congr (Multiplicative.ofAdd (α := ZMod n)).symm).trans (Nat.card_zmod n)

private theorem one_character (d q : ℕ) (hq : q.Prime) (hd : d ∣ q - 1) :
    ∃ f : Marker d →* MulAut (Marker q), Function.Injective f := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
  let v := u ^ (orderOf u / d)
  have hv : orderOf v = d := orderOf_pow_orderOf_div (orderOf_pos u).ne' (hu.symm ▸ hd)
  let S := Subgroup.zpowers v
  let e : Marker d ≃* S := mulEquivOfCyclicCardEq (by
    rw [marker_card, Nat.card_zpowers, hv])
  have h : ∀ k : ℕ, Nat.card (Marker q) = k →
      Nonempty (MulAut (Marker q) ≃* (ZMod k)ˣ) := by
    rintro _ rfl
    exact ⟨IsCyclic.mulAutMulEquiv (Marker q)⟩
  let a := (h q (marker_card q)).some.symm
  exact ⟨a.toMonoidHom.comp (S.subtype.comp e.toMonoidHom),
    a.injective.comp (S.subtype_injective.comp e.injective)⟩

private theorem many_characters {ι : Type} (n q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hd : ∀ i, n i ∣ q i - 1) :
    ∃ f : ((i : ι) → Marker (n i)) →* MulAut ((i : ι) → Marker (q i)),
      Function.Injective f := by
  classical
  choose f hf using fun i => one_character (n i) (q i) (hq i) (hd i)
  let act : ((i : ι) → Marker (n i)) →* MulAut ((i : ι) → Marker (q i)) :=
    { toFun := fun x => MulEquiv.piCongrRight fun i => f i (x i)
      map_one' := by simp; rfl
      map_mul' := by
        intro x y
        apply MulEquiv.ext
        intro z
        funext i
        simp only [MulEquiv.piCongrRight_apply, Pi.mul_apply, map_mul, MulAut.mul_apply] }
  refine ⟨act, ?_⟩
  intro x y h
  funext i
  apply hf i
  apply MulEquiv.ext
  intro a
  have heq := congrArg (fun k : MulAut ((j : ι) → Marker (q j)) =>
    k (Pi.mulSingle i a) i) h
  simpa only [act, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.piCongrRight_apply,
    Pi.mulSingle_eq_same] using heq

/-- A finite abelian group acts faithfully on a cyclic group of squarefree order
coprime to any prescribed positive integer. -/
theorem characters (A : Type) [CommGroup A] [Finite A] (avoid : ℕ) (ha : 0 < avoid) :
    ∃ (N : Type) (_ : CommGroup N), Finite N ∧ IsCyclic N ∧
      (Nat.card N).Coprime avoid ∧ Squarefree (Nat.card N) ∧
      ∃ α : A →* MulAut N, Function.Injective α := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let m := ∏ i, n i
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (Nat.zero_lt_of_lt (hn i)).ne'
  let U := {q : ℕ | q.Prime ∧ q ≡ 1 [MOD m]} \ Set.Iic avoid
  have hU : U.Infinite := (Nat.infinite_setOfPred_prime_modEq_one hm).sdiff
    (Set.finite_Iic avoid)
  let : Infinite U := hU.to_subtype
  let j : ι ↪ U := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding U))
  let q : ι → ℕ := fun i => j i
  have hq (i : ι) : (q i).Prime := (j i).property.1.1
  have hq' : Function.Injective q := fun _ _ h => j.injective (Subtype.ext h)
  have hr : Pairwise (Function.onFun IsRelPrime q) :=
    fun i k h => Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (hq i) (hq k)).mpr <| hq'.ne h
  have hd (i : ι) : n i ∣ q i - 1 :=
    (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans
      ((Nat.modEq_iff_dvd' (hq i).one_le).mp (j i).property.1.2.symm)
  let (i : ι) : NeZero (q i) := ⟨(hq i).ne_zero⟩
  let N := (i : ι) → Marker (q i)
  have hc : Nat.card N = ∏ i, q i := by simp only [N, Nat.card_pi, marker_card]
  refine ⟨N, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · let g : N := fun _ => .ofAdd 1
    refine isCyclic_iff_exists_natCard_le_orderOf.mpr ⟨g, ?_⟩
    rw [hc]
    apply Nat.le_of_dvd (orderOf_pos g)
    refine Fintype.prod_dvd_of_isRelPrime hr fun i => ?_
    have h := congrFun (pow_orderOf_eq_one g) i
    have ho : orderOf (g i) = q i := by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    rw [← ho]
    exact orderOf_dvd_of_pow_eq_one h
  · rw [hc]
    refine Nat.Coprime.prod_left fun i _ => (hq i).coprime_iff_not_dvd.mpr ?_
    exact fun h => (j i).property.2 (Nat.le_of_dvd ha h)
  · rw [hc]
    exact Finset.squarefree_prod_of_pairwise_isCoprime (hr.set_pairwise _)
      fun i _ => (Nat.prime_iff.mp (hq i)).squarefree
  · obtain ⟨f, hf⟩ := many_characters n q hq hd
    exact ⟨f.comp e.toMonoidHom, hf.comp e.injective⟩

end AC
