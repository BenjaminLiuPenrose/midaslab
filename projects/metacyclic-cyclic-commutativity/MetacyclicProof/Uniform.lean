module
public import MetacyclicProof.Weight

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

theorem lift_unit {d m i : ℕ} (hm : 0 < m) (hd : d ∣ m) (hi : d.Coprime i) :
    ∃ k, m.Coprime k ∧ k ≡ i [MOD d] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime _ hi.symm)
  refine ⟨u.val.val,(ZMod.val_coe_unit_coprime u).symm,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.cast_natCast hd,ZMod.natCast_zmod_val,
    ← ZMod.unitsMap_val hd,hu]
  rfl

theorem divides (x : G) : orderOf x ∣ Nat.card G := by
  rw [← Nat.card_zpowers]
  exact card_subgroup_dvd_card _

theorem stable {k : ℕ} (h : (Nat.card G).Coprime k) (x : G) :
    weight (x^k) = weight x ∧ generated G (x^k) = generated G x := by
  have e : orderOf (x^k) = orderOf x := by
    rw [orderOf_pow,(h.of_dvd_left (divides x)).gcd_eq_one,Nat.div_one]
  exact ⟨by rw [weight,weight,e],Subtype.ext (eq_of_le_of_card_ge
    (zpowers_le.mpr ((zpowers x).pow_mem (mem_zpowers x) k)) (by
      change Nat.card (zpowers x) ≤ Nat.card (zpowers (x^k))
      rw [Nat.card_zpowers,Nat.card_zpowers,e]))⟩

variable {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (f : G →* Q)

theorem transport {q c : Q} (he : orderOf q = orderOf c) :
    ∃ k, (Nat.card G).Coprime k ∧ (Nat.card Q).Coprime k ∧ q^k = c := by
  have h : zpowers c ≤ zpowers q := by
    rw [IsCyclic.subgroup_le_iff_card_dvd,Nat.card_zpowers,Nat.card_zpowers,he]
  obtain ⟨i,rfl⟩ := natPower (h (mem_zpowers c))
  have hc : (orderOf q).Coprime i := by
    rw [orderOf_pow] at he
    exact (Nat.div_eq_self.mp he.symm).resolve_left (orderOf_pos q).ne'
  obtain ⟨k,hk,e⟩ := lift_unit (Nat.mul_pos (Nat.card_pos (α:=G)) (Nat.card_pos (α:=Q)))
    ((divides q).trans (dvd_mul_left _ _)) hc
  exact ⟨k,hk.of_dvd_left (dvd_mul_right _ _),hk.of_dvd_left (dvd_mul_left _ _),
    pow_eq_pow_iff_modEq.mpr e⟩

variable [Fintype G]

def partSum (u : Cyc G → ℚ) (q : Q) :=
  ∑ x : {x : G // f x = q}, weight x.val * u (generated G x.val)

theorem uniform (u : Cyc G → ℚ) {q c : Q} (he : orderOf q = orderOf c) :
    partSum f u q = partSum f u c := by
  obtain ⟨k,hg,hq,e⟩ := transport (G:=G) he
  have h (x : G) : f x = q ↔ f (powCoprime hg x) = c := by
    rw [powCoprime_apply,map_pow,← e]
    exact (powCoprime hq).injective.eq_iff.symm
  apply Fintype.sum_equiv ((powCoprime hg).subtypeEquiv h)
  intro x
  change _ = weight (x.val^k) * u (generated G (x.val^k))
  rw [(stable hg _).1,(stable hg _).2]

end
end MetaCsd
