module

public import Mathlib

@[expose] public section

/-!
The exceptional involution can be recorded in any target of even order.
An odd power separates its image from the odd-order part of the group.
-/

namespace AC

private theorem exception_embed {D A : Type} [Group D] [Finite D] [IsCyclic D]
    [CommGroup A] [Finite A] (ha : 2 ∣ Nat.card A) (hsq : ∀ x : D, x^2 = 1) :
    ∃ i : D →* A, Function.Injective i := by
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := D)
  have hd : Nat.card D ∣ 2 := hy ▸ orderOf_dvd_of_pow_eq_one (hsq y)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · have : Subsingleton D := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨a,ha'⟩ := exists_prime_orderOf_dvd_card' 2 ha
    let e : D ≃* Subgroup.zpowers a := mulEquivOfCyclicCardEq (by
      rw [h, Nat.card_zpowers, ha'])
    exact ⟨(Subgroup.zpowers a).subtype.comp e.toMonoidHom,
      Subtype.val_injective.comp e.injective⟩

private theorem exception_odd {D : Type} [Group D] {d : ℕ} (hd : Odd d)
    {x : D} (h : x^2 = 1) : x^d = x := by
  obtain ⟨k,hk⟩ := hd
  rw [hk, pow_succ, pow_mul, h, one_pow, one_mul]

theorem extra_two {C A T : Type} [CommGroup C] [Finite C] [CommGroup A] [Finite A]
    [Group T] [Finite T] (u : T →* C) (hu : Function.Injective u)
    (d : ℕ) (hd : Odd d) (ha : 2 ∣ Nat.card A) (w : C)
    (hx : ∀ x : T, (u x)^d ∈ Subgroup.zpowers w)
    (ht : ∀ x : T, (u x)^(2*d) = 1) (g : T →* A)
    (hg : ∀ x : T, g x = 1 ↔ (u x)^2 = 1) :
    ∃ j : T →* A, Function.Injective j := by
  let f := u^d
  have hf : f.range ≤ Subgroup.zpowers w := by
    rintro _ ⟨x,rfl⟩
    exact hx x
  have : IsCyclic f.range := Subgroup.isCyclic_of_le hf
  have fs : ∀ y : f.range, y^2 = 1 := by
    intro y
    obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
    apply Subtype.ext
    change ((u x)^d)^2 = 1
    rw [← pow_mul, Nat.mul_comm, ht]
  obtain ⟨i,hi⟩ := exception_embed ha fs
  refine ⟨(i.comp f.rangeRestrict) * g, (injective_iff_map_eq_one _).mpr ?_⟩
  intro x h
  change i (f.rangeRestrict x) * g x = 1 at h
  have hg' : g x ^ d = 1 := by
    rw [← map_pow, hg, map_pow, ← pow_mul, Nat.mul_comm, ht]
  have hh := congrArg (fun z : A ↦ z^d) h
  rw [mul_pow, hg', mul_one, one_pow, ← map_pow, exception_odd hd (fs _)] at hh
  rw [hh, one_mul] at h
  have hf' := (map_eq_one_iff i hi).mp hh
  have hx' : (u x)^d = 1 := congrArg Subtype.val hf'
  rw [exception_odd hd ((hg x).mp h)] at hx'
  exact (map_eq_one_iff u hu).mp hx'

end AC
