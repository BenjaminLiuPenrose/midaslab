module

public import Overgroups.Permutation

@[expose] public section

/-! A minimally transitive group of prime-power degree is a p-group. -/

namespace Overgroups
open Subgroup MulAction

/-- A Sylow subgroup containing a Sylow subgroup of a point stabilizer
has orbit length equal to the p-part of the degree. -/
theorem minimal_prime_power {X : Type} [Finite X] [Nonempty X]
    (M : Subgroup (Equiv.Perm X)) (hm : Minimal TransitiveOn M)
    {p a : ℕ} (hp : p.Prime) (ha : Nat.card X = p ^ a) : IsPGroup p M := by
  let : Fact p.Prime := ⟨hp⟩
  let : MulAction.IsPretransitive M X := ⟨fun x y => by
    obtain ⟨σ,hσ,he⟩ := hm.1 x y
    exact ⟨⟨σ,hσ⟩,he⟩⟩
  let z : X := Classical.arbitrary X
  let H := stabilizer M z
  let S : Sylow p H := Classical.arbitrary _
  obtain ⟨P,hP⟩ := S.exists_comap_subtype_eq
  have hd : ¬ p ∣ (P : Subgroup M).relIndex H := by
    change ¬ p ∣ ((P : Subgroup M).comap H.subtype).index
    rw [hP]
    exact S.not_dvd_index
  have he := sylow_intersection_index P H hd
  rw [inf_relIndex_right, show H.index = p ^ a from
    (index_stabilizer_of_transitive M z).trans ha, Nat.factorization_pow_self hp] at he
  have ho : orbit (P : Subgroup M) z = Set.univ := by
    rw [Set.eq_univ_iff_ncard, ← index_stabilizer, ha]
    exact he
  have hi : MulAction.IsPretransitive (P : Subgroup M) X :=
    (isPretransitive_iff_orbit_eq_univ z).mpr ho
  have ht : TransitiveOn ((P : Subgroup M).map M.subtype) := by
    intro x y
    obtain ⟨σ,hσ⟩ := MulAction.exists_smul_eq (P : Subgroup M) x y
    exact ⟨M.subtype σ.val, ⟨σ.val, σ.property, rfl⟩, hσ⟩
  have heq : (P : Subgroup M) = ⊤ := by
    apply Subgroup.map_injective M.subtype_injective
    rw [Subgroup.map_top, range_subtype]
    exact le_antisymm (map_subtype_le _) (hm.2 ht (map_subtype_le _))
  apply IsPGroup.of_card (n := (Nat.card M).factorization p)
  simpa only [heq,card_top] using P.card_eq_multiplicity

/-- Tracey's generator bound in prime-power degree, without assumptions
on the permutation group besides minimal transitivity. -/
theorem tracey_prime_power (X : Type) [Finite X] [Nonempty X] (M : Subgroup (Equiv.Perm X))
    (hm : Minimal TransitiveOn M) {p a : ℕ} (hp : p.Prime) (ha : Nat.card X = p ^ a)
    (b : ℕ) (hb : ∀ q : ℕ, (Nat.card X).factorization q ≤ b) :
    ∃ g : Fin (b+1) → Equiv.Perm X, closure (Set.range g) = M := by
  let : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent M := (minimal_prime_power M hm hp ha).isNilpotent
  exact tracey_solvable X M hm b hb

/-- In particular a+1 generators suffice when the degree is p^a. -/
theorem tracey_prime_power_degree {X : Type} [Finite X] [Nonempty X]
    (M : Subgroup (Equiv.Perm X)) (hm : Minimal TransitiveOn M)
    {p a : ℕ} (hp : p.Prime) (ha : Nat.card X = p ^ a) :
    ∃ g : Fin (a+1) → Equiv.Perm X, closure (Set.range g) = M := by
  apply tracey_prime_power X M hm hp ha
  intro q
  rw [ha, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization]
  by_cases h : p = q <;> simp [h]

end Overgroups
