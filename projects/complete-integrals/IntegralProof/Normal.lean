module
public import Mathlib

open Subgroup
namespace IntegralTest
variable {H : Type*} [Group H]

public theorem cyclic_action (X : Subgroup H) (hc : IsCyclic X) :
    ⁅normalizer (X : Set H), normalizer (X : Set H)⁆ ≤ centralizer (X : Set H) := by
  obtain ⟨z, hz⟩ := X.isCyclic_iff_exists_zpowers_eq.mp hc
  have hzm : z ∈ X := hz ▸ mem_zpowers z
  have pow (a : H) (ha : a ∈ normalizer (X : Set H)) :
      ∃ i : ℤ, z ^ i = MulAut.conj a z := by
    apply mem_zpowers_iff.mp
    rw [hz]
    exact (mem_normalizer_iff.mp ha z).mp hzm
  apply commutator_le.mpr
  intro a ha b hb
  obtain ⟨i, ei⟩ := pow a ha
  obtain ⟨j, ej⟩ := pow b hb
  apply mem_centralizer_iff.mpr
  intro x hx
  let y := (b * a)⁻¹ * x * ((b * a)⁻¹)⁻¹
  have hy : y ∈ X := (mem_normalizer_iff.mp
    ((normalizer (X : Set H)).inv_mem ((normalizer (X : Set H)).mul_mem hb ha)) x).mp hx
  have eq : MulAut.conj a (MulAut.conj b y) = MulAut.conj b (MulAut.conj a y) := by
    rw [← hz] at hy
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hy
    rw [← hk, map_zpow, map_zpow, ← ej, map_zpow, ← ei, map_zpow, map_zpow,
      ← ei, map_zpow, ← ej, ← zpow_mul z i j, ← zpow_mul z j i, mul_comm i j]
  simp only [MulAut.conj_apply, y] at eq
  rw [commutatorElement_def]
  calc
    _ = ((b * a)⁻¹ * x * ((b * a)⁻¹)⁻¹ |> fun t => b * (a * t * a⁻¹) * b⁻¹) *
        (a * b * a⁻¹ * b⁻¹) := by dsimp; group
    _ = _ := by dsimp; rw [← eq]; group

public theorem normalizes (K : Subgroup H) :
    K ≤ normalizer (↑⁅K,K⁆ : Set H) := by
  have aux (g : H) (hg : g ∈ K) (x : H) (hx : x ∈ ⁅K,K⁆) :
      g * x * g⁻¹ ∈ ⁅K,K⁆ := by
    have h := (⁅K,K⁆ : Subgroup H).mul_mem
      (commutator_mem_commutator hg (K.commutator_le_self hx)) hx
    rwa [commutatorElement_def, inv_mul_cancel_right] at h
  intro g hg
  apply mem_normalizer_iff.mpr
  intro x
  refine ⟨aux g hg x, fun hx => ?_⟩
  have h := aux g⁻¹ (K.inv_mem hg) _ hx
  simpa [mul_assoc] using h


public theorem maximal_two {X Y D : Subgroup H} (a : X ≤ Y) (b : Y ≤ D)
    (h : X.relIndex D = 2) : Y ≤ X ∨ D ≤ Y := by
  have e := X.relIndex_mul_relIndex Y D a b
  rw [h] at e
  have d : X.relIndex Y ∣ 2 := ⟨_, e.symm⟩
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ d with h1|h2
  · exact Or.inl (relIndex_eq_one.mp h1)
  · rw [h2] at e
    exact Or.inr (relIndex_eq_one.mp (by omega))

public theorem central_two {X D : Subgroup H} (a : X ≤ D) (h : X.relIndex D = 2)
    (hc : D ≤ centralizer (X : Set H)) :
    ∀ x ∈ D, ∀ y ∈ D, x * y = y * x := by
  intro x hx y hy
  have sub : X ≤ D ⊓ centralizer {x} := by
    refine le_inf a ?_
    intro z hz
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (hc hx) z hz)
  rcases maximal_two sub inf_le_left h with he|he
  · exact mem_centralizer_iff.mp (hc hy) x (he ⟨hx, mem_centralizer_singleton_iff.mpr rfl⟩)
  · exact (mem_centralizer_singleton_iff.mp (he hy).2).symm

public theorem obstruction (K : Subgroup H) (hc : IsCyclic ↥⁅K,K⁆)
    (hi : (⁅K,K⁆ : Subgroup H).relIndex ⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆ = 2) :
    ∀ x ∈ ⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆, ∀ y ∈ ⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆, x * y = y * x := by
  let X : Subgroup H := ⁅K,K⁆
  let D := ⁅(⊤ : Subgroup H),(⊤ : Subgroup H)⁆
  let N := normalizer (X : Set H)
  have xd : X ≤ D := commutator_mono le_top le_top
  have dn : D ≤ N := (normal_subgroupOf_iff_le_normalizer xd).mp
    (normal_of_index_eq_two hi)
  haveI nn : N.Normal := by
    constructor
    intro x hx g
    have h := N.mul_mem (dn (commutator_mem_commutator
      (mem_top g) (mem_top x))) hx
    rwa [commutatorElement_def, inv_mul_cancel_right] at h
  have xn : X ≤ ⁅N,N⁆ := commutator_mono (normalizes K) (normalizes K)
  have nd : ⁅N,N⁆ ≤ D := commutator_mono le_top le_top
  apply central_two xd hi
  rcases maximal_two xn nd hi with he|he
  · haveI nx : X.Normal := (le_antisymm he xn) ▸ commutator_normal N N
    have nt : N = ⊤ := normalizer_eq_top X
    rw [nt] at he
    exact (show False from by
      have e : X.relIndex D = 1 := relIndex_eq_one.mpr he
      exact (by decide : (1 : ℕ) ≠ 2) (e.symm.trans hi)).elim
  · exact he.trans (cyclic_action X hc)

end IntegralTest
