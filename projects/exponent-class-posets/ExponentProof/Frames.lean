module
public import ExponentProof.Defs
public import ExponentProof.Lattice

@[expose] public section
namespace ExpClasses
open Subgroup Monoid

variable {G : Type*} [Group G] {a b : ℕ}

variable [Finite G]

theorem choose_frame (H : Subgroup G) : ∃ u : ℕ → G, Exact (exponent H) u ∧
    Set.range u ⊆ H := by
  have aux (p : ℕ) : ∃ x : G, x ∈ H ∧
      (p.Prime → orderOf x = p^(exponent H).factorization p) ∧ (¬p.Prime → x = 1) := by
    by_cases hp : p.Prime
    · obtain ⟨⟨x,hx⟩,he⟩ := hp.exists_orderOf_eq_pow_factorization_exponent H
      rw [Subgroup.orderOf_mk] at he
      exact ⟨x,hx,fun _ => he,fun hn => (hn hp).elim⟩
    · exact ⟨1,H.one_mem,fun h => (hp h).elim,fun _ => rfl⟩
  choose u hu using aux
  refine ⟨u,⟨exponent_ne_zero_of_finite,fun p => (hu p).2.1,fun p => (hu p).2.2⟩,?_⟩
  rintro _ ⟨p,rfl⟩
  exact (hu p).1

omit [Finite G] in
theorem bounded {S : Set G} {H : Subgroup G} (h : S ⊆ H) : Bound (exponent H) S := by
  intro x hx
  apply orderOf_dvd_iff_pow_eq_one.mp
  have e := order_dvd_exponent (⟨x,closure_le H |>.mpr h <| hx⟩ : H)
  rwa [Subgroup.orderOf_mk] at e

omit [Finite G] in
theorem exact_exp {u : ℕ → G} {S : Set G} (h : Exact a u)
    (le : Set.range u ⊆ S) (bnd : Bound a S) : exponent (closure S) = a := by
  apply Nat.dvd_antisymm
  · rw [exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨x,hx⟩
    exact Subtype.ext (bnd x hx)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  have do' := order_dvd_exponent
    (⟨u p,subset_closure (le ⟨p,rfl⟩)⟩ : closure S)
  rw [Subgroup.orderOf_mk,h.2.1 p hp] at do'
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization h.1).mp hd)).trans do'

theorem compatibility : Link G a b ↔ Compatible G a b := by
  constructor
  · rintro ⟨H,K,h,rfl,rfl⟩
    obtain ⟨u,hu,le⟩ := choose_frame H
    obtain ⟨v,hv,le'⟩ := choose_frame K
    exact ⟨u,v,hu,hv,bounded le,bounded (Set.union_subset (Set.Subset.trans le h) le')⟩
  · rintro ⟨u,v,hu,hv,b1,b2⟩
    exact ⟨_,_,closure_mono Set.subset_union_left,exact_exp hu (Set.Subset.refl _) b1,
      exact_exp hv Set.subset_union_right b2⟩

end ExpClasses
