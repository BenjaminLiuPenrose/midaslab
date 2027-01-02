module
public import Mathlib

open Subgroup ArithmeticFunction
namespace CycReal

@[expose] public noncomputable def cyc (G : Type*) [Group G] : ℕ := Nat.card {H : Subgroup G // IsCyclic H}

variable (G : Type*) [Group G] [Finite G] [IsCyclic G]

private noncomputable def indices : Subgroup G ≃ ↥(Nat.card G).divisors :=
  Equiv.ofBijective (fun U => ⟨U.index, Nat.mem_divisors.mpr ⟨U.index_dvd_card,Nat.card_pos.ne'⟩⟩) (by
    constructor
    · intro U V he
      have e : U.index = V.index := congrArg Subtype.val he
      exact le_antisymm (IsCyclic.subgroup_le_iff_index_dvd.mpr e.symm.dvd)
        (IsCyclic.subgroup_le_iff_index_dvd.mpr e.dvd)
    · rintro ⟨d,hd⟩
      obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
      have dvd := (Nat.mem_divisors.mp hd).1
      have dp := Nat.pos_of_dvd_of_pos dvd Nat.card_pos
      refine ⟨zpowers (g^d), Subtype.ext ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := zpowers (g^d)))
      change Nat.card ↥(zpowers (g^d)) * (zpowers (g^d)).index = _ * d
      rw [card_mul_index,Nat.card_zpowers,orderOf_pow_of_dvd dp.ne' (by rwa [hg]),hg,
        Nat.div_mul_cancel dvd])

public theorem num_subgroups : Nat.card (Subgroup G) = sigma 0 (Nat.card G) := by
  rw [Nat.card_congr (indices G), Nat.card_eq_fintype_card,Fintype.card_coe,sigma_zero_apply]

public theorem num_cosets :
    Nat.card (Σ U : Subgroup G, G ⧸ U) = sigma 1 (Nat.card G) := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  rw [Nat.card_sigma, sigma_one_apply, ← Finset.sum_attach (Nat.card G).divisors]
  exact Fintype.sum_equiv (indices G) _ (fun i => i.val) fun U => U.index_eq_card.symm

variable {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]

private noncomputable def products (co : (Nat.card X).Coprime (Nat.card Y)) :
    Subgroup X × Subgroup Y ≃ Subgroup (X × Y) :=
  Equiv.ofBijective (fun t => t.1.prod t.2) (by
    constructor
    · rintro ⟨U,V⟩ ⟨U',V'⟩ e
      change U.prod V = U'.prod V' at e
      apply Prod.ext
      · ext x
        simpa [Subgroup.mem_prod] using SetLike.ext_iff.mp e (x,1)
      · ext y
        simpa [Subgroup.mem_prod] using SetLike.ext_iff.mp e (1,y)
    · intro H
      let U := H.map (MonoidHom.fst X Y)
      let V := H.map (MonoidHom.snd X Y)
      refine ⟨(U,V), Eq.symm (eq_of_le_of_card_ge ?_ ?_)⟩
      · exact fun z hz => ⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩
      · change Nat.card ↥(U.prod V) ≤ Nat.card H
        rw [Nat.card_congr (U.prodEquiv V).toEquiv,Nat.card_prod]
        exact Nat.le_of_dvd Nat.card_pos
          ((co.of_dvd U.card_subgroup_dvd_card V.card_subgroup_dvd_card).mul_dvd_of_dvd_of_dvd
            (H.card_map_dvd _) (H.card_map_dvd _)))

public theorem prod_counts (co : (Nat.card X).Coprime (Nat.card Y)) :
    Nat.card (Subgroup (X × Y)) = Nat.card (Subgroup X)*Nat.card (Subgroup Y) ∧
    cyc (X × Y) = cyc X * cyc Y := by
  constructor
  · rw [Nat.card_congr (products co).symm,Nat.card_prod]
  let e : {t : Subgroup X × Subgroup Y // IsCyclic t.1 ∧ IsCyclic t.2} ≃
      {U : Subgroup X // IsCyclic U} × {V : Subgroup Y // IsCyclic V} :=
    ⟨fun t => (⟨t.val.1,t.property.1⟩,⟨t.val.2,t.property.2⟩),
     fun t => ⟨(t.1.val,t.2.val),t.1.property,t.2.property⟩,fun _ => rfl, fun _ => rfl⟩
  have u : ∀ t : Subgroup X × Subgroup Y,
      (IsCyclic t.1 ∧ IsCyclic t.2) ↔ IsCyclic ↥(products co t) := by
    rintro ⟨U,V⟩
    change IsCyclic U ∧ IsCyclic V ↔ IsCyclic ↥(U.prod V)
    rw [(U.prodEquiv V).isCyclic, Group.isCyclic_prod_iff,
      and_iff_left (co.of_dvd U.card_subgroup_dvd_card V.card_subgroup_dvd_card)]
  unfold cyc
  rw [← Nat.card_prod]
  exact Nat.card_congr (((products co).subtypeEquiv u).symm.trans e)

end CycReal
