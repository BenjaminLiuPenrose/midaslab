module

public import Overgroups.Crown
public import Overgroups.Cohomology
public import Overgroups.Numerical

@[expose] public section

/-!
# Reducing the general theorem to inputs independent of the permutation action

There is no hypothesis on the prime divisors of proper subgroup indices
in finite simple groups. The four external inputs here are propositions.
-/

namespace Overgroups
open Subgroup

def GeneratedBy (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ g : Fin d → G, Relative ⊥ ⊤ g

def Monolith {L : Type} [Group L] (N : Subgroup L) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ U : Subgroup L, U.Normal → U ≠ ⊥ → N ≤ U

/-- The structure theorem for finite groups requiring more generators than
any proper quotient, restricted to the case with no abelian minimal normal. -/
def CriticalCrowns : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G], ¬ Group.IsSolvable G →
    (∀ U : Subgroup G, U.Normal → IsMulCommutative U → U = ⊥) →
    ∀ d : ℕ, 2 ≤ d → ¬ GeneratedBy G d →
    (∀ U : Subgroup G, U.Normal → U ≠ ⊥ → ∃ g : Fin d → G, Relative U ⊤ g) →
    ∃ (R : Subgroup G) (_ : R.Normal) (_ : R ≠ ⊥) (N : Subgroup (G ⧸ R))
      (S : Type) (_ : Group S) (_ : Finite S) (t r : ℕ),
      Monolith N ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
      1 ≤ t ∧ 1 ≤ r ∧ Nonempty (N ≃* (Fin t → S)) ∧ Nonempty (Crown G N r)

/-- Two size bounds on a finite nonabelian simple group S. The integer o
is the outer automorphism group order, since S is centerless. -/
def SimpleSizes : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → ¬ IsMulCommutative S →
    60 ≤ Nat.card S ∧ ∃ o : ℕ, Nat.card (MulAut S) = Nat.card S * o ∧ o^3 ≤ Nat.card S

/-- Sufficient part of the nonabelian crown generation criterion, using
the lower bound 53/90 on conditional generation and the upper bound
t |N| |Out(S)| for automorphisms of L inducing the identity on L modulo N. -/
def CrownGeneration : Prop :=
  ∀ (G L S : Type) [Group G] [Group L] [Group S] [Finite G] [Finite L] [Finite S]
    (N : Subgroup L) (t r d o : ℕ), Monolith N → IsSimpleGroup S → ¬ IsMulCommutative S →
    1 ≤ t → 1 ≤ r → 2 ≤ d → Nonempty (N ≃* (Fin t → S)) → Crown G N r →
    GeneratedBy L d → Nat.card (MulAut S) = Nat.card S * o →
    90 * (r+1) * (t * Nat.card N * o) ≤ 53 * (Nat.card N)^d → GeneratedBy G d

private theorem generated_quotient {G : Type} [Group G] (R : Subgroup G) [R.Normal]
    {d : ℕ} (h : ∃ g : Fin d → G, Relative R ⊤ g) : GeneratedBy (G ⧸ R) d := by
  obtain ⟨g,hg⟩ := h
  let q := QuotientGroup.mk' R
  refine ⟨fun i => q (g i), fun _ => mem_top _, ?_⟩
  intro U _ hu x _
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective R x
  have hr : R ≤ U.comap q := by
    intro z hz
    change (z : G ⧸ R) ∈ U
    rw [(QuotientGroup.eq_one_iff z).mpr hz]
    exact one_mem _
  exact hg.2 (U.comap q) hr hu (mem_top y)

theorem nonabelian_of_crowns (structureThm : CriticalCrowns)
    (sizes : SimpleSizes) (generation : CrownGeneration) : NonabelianGeneration := by
  intro G _ _ _ hsol hsem H hr hcore b hb hm
  have hne : H.index ≠ 1 := by
    intro h
    have he := hcore ⊤ inferInstance (le_of_eq (index_eq_one.mp h).symm)
    exact top_ne_bot he
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
  have hb1 : 1 ≤ b := (hp.factorization_pos_of_dvd H.index_ne_zero hpd).trans_le (hb p)
  change GeneratedBy G (b+1)
  by_contra hfail
  obtain ⟨R,hR,hneR,N,S,gs,fs,t,r,hmon,hsim,hna,ht,hr1,⟨e⟩,⟨c⟩⟩ :=
    structureThm G hsol hsem (b+1) (by omega) hfail hm
  obtain ⟨h60,o,haut,ho⟩ := sizes S hsim hna
  have hcard : Nat.card N = Nat.card S ^ t := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
  have hN : 1 < Nat.card N := by rw [hcard]; exact Nat.one_lt_pow (by omega) (by omega)
  have hk := crown_length c hN (by omega) hcard H hr hb
  apply hfail
  apply generation G (G ⧸ R) S N t r (b+1) o hmon hsim hna ht hr1 (by omega)
    ⟨e⟩ c (generated_quotient R (hm R hR hneR)) haut
  rw [hcard]
  exact numerical_of_cube h60 hb1 ht ho (Nat.add_le_add_right hk 1)

/-- All inputs here concern abstract finite groups and have no stabilizer
or permutation degree hypotheses. Their proofs remain external. -/
theorem tracey_of_crowns (h1 : FaithfulH1Bound) (structureThm : CriticalCrowns)
    (sizes : SimpleSizes) (generation : CrownGeneration) : Tracey :=
  tracey_of_h1 h1 (nonabelian_of_crowns structureThm sizes generation)

end Overgroups
