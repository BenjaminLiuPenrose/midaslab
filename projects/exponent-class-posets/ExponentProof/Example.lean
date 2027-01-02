module
public import ExponentProof.NormSix

@[expose] public section
namespace Sharp
open Equiv Equiv.Perm SemidirectProduct Monoid Subgroup ExpClasses

def e0 : V := Multiplicative.ofAdd ⟨fun i => if i = 0 then 1 else 0, by
  change (if (5:I) = 0 then (1:F) else 0) = 0
  decide⟩

theorem ord_e : orderOf e0 = 3 := by
  apply orderOf_eq_prime (cubeV _)
  intro e
  have h := congrArg (fun v => atV v 0) e
  exact (by decide : (1:F) ≠ 0) h

theorem pull (H : Subgroup A) (h : ¬ 3 ∣ exponent H) :
    exponent (H.comap proj) = exponent H * 3 := by
  apply Nat.dvd_antisymm
  · rw [exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨x,hx⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow,pow_mul]
    apply ker3
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one]
    have hm : proj x ∈ H := hx
    have hs := order_dvd_exponent (⟨proj x,hm⟩ : H)
    rwa [Subgroup.orderOf_mk] at hs
  have he : (inl e0 : E) ∈ H.comap proj := H.one_mem
  have h3 := order_dvd_exponent (⟨inl e0,he⟩ : H.comap proj)
  rw [Subgroup.orderOf_mk, orderOf_injective inl inl_injective,ord_e] at h3
  let j := (secA.comp H.subtype).codRestrict (H.comap proj) (fun x => x.property)
  have inj : Function.Injective j := fun _ _ eq =>
    Subtype.ext (inr_injective (φ := act) (congrArg Subtype.val eq))
  obtain ⟨k,hk⟩ := exponent_dvd_of_monoidHom j inj
  rw [hk] at h3 ⊢
  exact Nat.mul_dvd_mul_left _ ((Nat.prime_three.dvd_mul.mp h3).resolve_left h)

theorem first : Link E 15 30 := by
  have e : exponent (zpowers r) = 5 := (cyclic_exp _).trans ordR
  refine ⟨_,_, comap_mono (f := proj) rd, ?_, ?_⟩
  · rw [pull _ (by rw [e]; decide),e]
  rw [pull _ (by rw [expD]; decide),expD]

theorem second : Link E 30 60 := by
  let s := (Finset.univ : Finset I).erase 5
  have hs : s.card = 5 := by simp [s,I]
  let f := secA.comp (alternatingGroup.ofSubtype s)
  have ij : Function.Injective f := inr_injective.comp alternatingGroup.ofSubtype_injective
  have ji : Function.Injective secA := inr_injective
  exact ⟨f.range, secA.range, fun _ ⟨x,hx⟩ => ⟨_,hx⟩,
    (exponent_eq_of_mulEquiv (MonoidHom.ofInjective ij)).symm.trans (size5 hs).2.2,
    (exponent_eq_of_mulEquiv (MonoidHom.ofInjective ji)).symm.trans expA⟩

theorem fails : ¬ Partial E := fun h => missing (h.2.2 first second)

theorem expE : exponent E = 180 := by
  have l : 60 ∣ exponent E := expA ▸ exponent_dvd_of_monoidHom secA inr_injective
  have u : exponent E ∣ 180 := by
    rw [exponent_dvd_iff_forall_pow_eq_one]
    intro x
    rw [show 180 = 60*3 by decide,pow_mul]
    apply ker3
    rw [map_pow, ← expA, ← orderOf_dvd_iff_pow_eq_one]
    exact order_dvd_exponent _
  have ne : exponent E ≠ 60 := by
    intro e
    obtain ⟨K,ek⟩ := first.left
    exact missing ⟨K,⊤,le_top,ek,(exponent_eq_of_mulEquiv topEquiv).trans e⟩
  have le := Nat.le_of_dvd (by decide : 0 < 180) u
  have nt : exponent E ≠ 120 := fun h => (by decide : ¬120 ∣ 180) (h ▸ u)
  have := exponent_ne_zero_of_finite (G := E)
  omega

end Sharp
