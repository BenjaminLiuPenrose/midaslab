module

public import GapProof.Base

@[expose] public section

/-!
# A cyclic maximal subgroup at an odd prime

In a noncyclic group of order p^(m+3) with a cyclic maximal subgroup,
the p^(m+1)-power map is a homomorphism. Its kernel is the only
noncyclic maximal subgroup. The proof below first proves the product
formula with the left factor in the given cyclic subgroup.
-/
namespace Gap.OddAux

open Subgroup
open scoped Pointwise Classical

variable {p m : ℕ} [hp : Fact p.Prime] {K : Type} [Group K] [Finite K]

/-- The powers of every element vanish one step early in a noncyclic p-group. -/
theorem early_pow (hk : Nat.card K = p^(m+1)) (hn : ¬ IsCyclic K)
    (x : K) : x ^ (p^m) = 1 := by
  have hd : orderOf x ∣ p^(m+1) :=
    orderOf_dvd_of_pow_eq_one (show x ^ p^(m+1) = 1 by rw [← hk]; exact pow_card_eq_one')
  obtain ⟨d,hle,hd⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  have ne : d ≠ m+1 := by
    rintro rfl
    exact hn (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x,hd.trans hk.symm⟩)
  exact orderOf_dvd_iff_pow_eq_one.mp (hd.symm ▸ pow_dvd_pow p (show d ≤ m by omega))

private theorem geom_congr (ho : p ≠ 2) {r : ℕ} (hr : 1 ≡ r [MOD p]) :
    (∑ i ∈ Finset.range p, r^i) ≡ p [MOD p^2] := by
  obtain ⟨b,hb⟩ := Nat.modEq_iff_dvd.mp hr
  have e : (r:ℤ) = 1 + p * b := by push_cast at hb; linarith
  symm
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  rw [e]
  simpa only [one_pow, mul_one] using odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b
    (hp.out.odd_of_ne_two ho)

omit [Finite K] in
private theorem geometric (a x : K) (r : ℕ) (he : x*a*x⁻¹ = a^r) (n : ℕ) :
    (a*x)^n = a^(∑ i ∈ Finset.range n, r^i) * x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ih,geom_sum_succ,Nat.add_comm, pow_add, pow_one,
      pow_mul, ← he,conj_pow, pow_succ' x]
    group

/-- Conjugation on a normal cyclic subgroup acts by one exponent, congruent to one
modulo p because a nontrivial element of the subgroup belongs to the center. -/
private theorem action_exponent (hg : IsPGroup p K) (A : Subgroup K)
    [A.Normal] [IsCyclic A] (x : K) :
    ∃ r : ℕ, 1 ≡ r [MOD p] ∧ ∀ a ∈ A, x*a*x⁻¹ = a^r := by
  by_cases ht : A = ⊥
  · subst A
    exact ⟨1, Nat.ModEq.refl _, by simp⟩
  obtain ⟨b,hb⟩ := A.isCyclic_iff_exists_zpowers_eq.mp ‹_›
  have h : x*b*x⁻¹ ∈ zpowers b := by
    rw [hb]
    exact Subgroup.Normal.conj_mem _ (hb ▸ mem_zpowers b) x
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
  have act (a : K) (ha : a ∈ A) : x*a*x⁻¹ = a^r := by
    rw [← hb] at ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp ha)
    rw [← conj_pow, ← hr, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have : Group.IsNilpotent K := hg.isNilpotent
  have nz := Group.IsNilpotent.inf_center_ne_bot_of_normal ht
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (show ¬ ((A ⊓ center K : Subgroup K) : Set K) ⊆
      ((⊥ : Subgroup K) : Set K) from fun h => nz (le_bot_iff.mp h))
  have he : z^1 = z^r := by
    rw [pow_one,← act z hz.1, (Subgroup.mem_center_iff.mp hz.2 x),mul_inv_cancel_right]
  exact ⟨r,(pow_eq_pow_iff_modEq.mp he).of_dvd (hg.dvd_orderOf hz'),act⟩

omit [Finite K] in
private theorem comm {A : Subgroup K} [IsCyclic A] {a b : K}
    (ha : a ∈ A) (hb : b ∈ A) : Commute a b :=
  congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨a,ha⟩ : A) ⟨b,hb⟩)

private theorem split_pow (ho : p ≠ 2) (hg : IsPGroup p K)
    (A : Subgroup K) [A.Normal] [IsCyclic A]
    (hi : A.index = p) (hs : Nat.card A = p^(m+2))
    (a : K) (ha : a ∈ A) (x : K) :
    (a*x)^(p^(m+1)) = a^(p^(m+1)) * x^(p^(m+1)) := by
  obtain ⟨r,hr,h⟩ := action_exponent hg A x
  have hx : x^p ∈ A := by rw [← hi]; exact A.pow_index_mem x
  have he := (geom_congr ho hr).mul_left' (p^m)
  rw [← pow_add, ← pow_succ] at he
  rw [pow_succ',pow_mul,geometric a x r (h a ha), (comm (A.pow_mem ha _) hx).mul_pow,
    ← pow_mul,← pow_mul x]
  congr 1
  rw [Nat.mul_comm, Nat.mul_comm p]
  exact pow_eq_pow_iff_modEq.mpr (he.of_dvd (hs ▸ A.orderOf_dvd_natCard ha))

private theorem power_hom (ho : p ≠ 2) (hg : IsPGroup p K)
    (A : Subgroup K) [A.Normal] [IsCyclic A]
    (hi : A.index = p) (hs : Nat.card A = p^(m+2))
    (a x : K) :
    (a*x)^(p^(m+1)) = a^(p^(m+1)) * x^(p^(m+1)) := by
  have h := split_pow ho hg A hi hs
  by_cases hx : x ∈ A
  · have ha : a^(p^(m+1)) ∈ A := by
      rw [pow_succ',pow_mul]
      exact A.pow_mem (show a^p ∈ A by rw [← hi]; exact A.pow_index_mem _) _
    have eh := mul_pow_mul x a (p^(m+1))
    rw [h x hx, mul_assoc, (comm ha hx).eq, ← mul_assoc, (Commute.self_pow x _).symm.eq,
      mul_assoc] at eh
    exact (mul_left_cancel eh).symm.trans (comm ha (A.pow_mem hx _)).symm.eq
  have : Group.IsNilpotent K := hg.isNilpotent
  have ht : A ⊔ zpowers x = ⊤ :=
    (hg.isCoatom_iff_index_eq_prime.mpr hi).2 _ (lt_of_le_not_ge le_sup_left
      (fun hle => hx (zpowers_le.mp (le_trans le_sup_right hle))))
  have ha : a ∈ ((A ⊔ zpowers x : Subgroup K) : Set K) := by rw [ht]; trivial
  rw [normal_mul] at ha
  obtain ⟨b,hb,t,ht',rfl⟩ := Set.mem_mul.mp ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp ht')
  rw [mul_assoc,h b hb,h b hb, ((Commute.self_pow x i).symm).mul_pow, mul_assoc]

/-- If an index-p subgroup is cyclic and has order at least p², there is a
unique noncyclic subgroup of that same order. -/
theorem exceptional (ho : p ≠ 2) (hk : Nat.card K = p^(m+3)) (hn : ¬ IsCyclic K)
    (A : Subgroup K) (hc : IsCyclic A) (hi : A.index = p) (hs : Nat.card A = p^(m+2)) :
    ∃ S : Subgroup K, S ≠ ⊤ ∧ ∀ H : Subgroup K, Nat.card H = p^(m+2) →
       (¬ IsCyclic H ↔ S ≤ H) := by
  have hg := IsPGroup.of_card hk
  have : Group.IsNilpotent K := hg.isNilpotent
  have : A.Normal := Subgroup.NormalizerCondition.normal_of_coatom A
    Group.normalizerCondition_of_isNilpotent (hg.isCoatom_iff_index_eq_prime.mpr hi)
  let f : K →* K :=
    { toFun := fun x => x ^ (p^(m+1))
      map_one' := one_pow _
      map_mul' := power_hom ho hg A hi hs }
  have low (H : Subgroup K) (hH : Nat.card H = p^(m+2)) :
      ¬ IsCyclic H ↔ H ≤ f.ker := by
    constructor
    · intro h x hx
      exact congrArg Subtype.val (early_pow hH h (⟨x,hx⟩ : H))
    · intro h c
      obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp c
      have he : (x : K) ^ (p^(m+1)) = 1 := h x.property
      have d := orderOf_dvd_of_pow_eq_one he
      rw [Subgroup.orderOf_coe,hx,hH,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at d
      omega
  have hft : f.ker ≠ ⊤ := fun e => ((low A hs).mpr (by rw [e]; exact le_top)) hc
  have hr : f.range ≤ A := by
    rintro x ⟨a,rfl⟩
    change a^(p^(m+1)) ∈ A
    rw [pow_succ',pow_mul]
    exact A.pow_mem (show a^p ∈ A by rw [← hi]; exact A.pow_index_mem _) _
  have hd : Nat.card f.range ∣ p := by
    obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_le hr)
    rw [← hx, ← Subgroup.orderOf_coe]
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨a,ha⟩ := MonoidHom.mem_range.mp x.property
    rw [← ha]
    change (a^(p^(m+1)))^p = 1
    rw [← pow_mul,← pow_succ]
    exact early_pow hk hn a
  have fi : f.ker.index = p := (hp.out.eq_one_or_self_of_dvd _ (index_ker f ▸ hd)).resolve_left
    (fun h => hft (index_eq_one.mp h))
  have fc : Nat.card f.ker = p^(m+2) := by
    apply Nat.eq_of_mul_eq_mul_right hp.out.pos
    rw [← pow_succ, ← hk, ← fi, card_mul_index]
  refine ⟨f.ker,hft,fun H hH => ?_⟩
  rw [low H hH]
  exact ⟨fun h => (eq_of_le_of_card_ge h (fc.trans hH.symm).le).ge,
    fun h => (eq_of_le_of_card_ge h (hH.trans fc.symm).le).ge⟩

end Gap.OddAux
