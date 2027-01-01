module

public import Overgroups.Generators

@[expose] public section

/-! Minimal normal subgroups and relative generation through a quotient. -/
namespace Overgroups
open Subgroup
variable {G : Type} [Group G] [Finite G]

/-- A nontrivial finite solvable group has a minimal normal subgroup
that is an abelian p-group. -/
theorem minimal_piece [Group.IsSolvable G] [Nontrivial G] :
    ∃ (N : Subgroup G) (p : ℕ), N ≠ ⊥ ∧ N.Normal ∧ IsMulCommutative N ∧
      p.Prime ∧ IsPGroup p N ∧
      ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N := by
  classical
  let s : Set (Subgroup G) := {U | U.Normal ∧ U ≠ ⊥}
  obtain ⟨N, ⟨hN,hne⟩, hmin⟩ := Set.Finite.exists_minimalFor id s (Set.toFinite _)
    ⟨⊤, inferInstance, top_ne_bot⟩
  have hminimal (U : Subgroup G) (hu : U.Normal) (h : U ≤ N) : U = ⊥ ∨ U = N := by
    by_cases h0 : U = ⊥
    · exact Or.inl h0
    exact Or.inr (le_antisymm h (hmin ⟨hu,h0⟩ h))
  have hc : IsMulCommutative N := by
    have hd := Group.IsSolvable.commutator_lt_of_ne_bot hne
    exact commutator_self_eq_bot_iff.mp ((hminimal _ (commutator_normal N N) hd.le).resolve_right hd.ne)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.card_eq_one.mp hne)
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p N := Classical.arbitrary _
  have hchar : (P : Subgroup N).Characteristic := P.characteristic_of_normal (normal_of_isMulCommutative _)
  have he : (P : Subgroup N).map N.subtype = N := by
    refine (hminimal _ inferInstance (map_subtype_le (P : Subgroup N))).resolve_left ?_
    intro hb
    exact P.ne_bot_of_dvd_card hd (map_injective N.subtype_injective (hb.trans (Subgroup.map_bot _).symm))
  have ht : (P : Subgroup N) = ⊤ :=
    map_injective N.subtype_injective (by rw [he, Subgroup.map_top, range_subtype])
  refine ⟨N, p, hne, hN, hc, hp, IsPGroup.of_card (n := (Nat.card N).factorization p) ?_, hminimal⟩
  simpa only [ht, card_top] using P.card_eq_multiplicity

/-- Enlarging H by a normal p-subgroup not already in H uses up at least
one p in the index, including for nonnormal H. -/
theorem exponent_drop (H N : Subgroup G) [N.Normal] {p : ℕ}
    (hp : p.Prime) (hn : IsPGroup p N) (hne : ¬ N ≤ H) :
    (H ⊔ N).index.factorization p < H.index.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hprod : H.relIndex (H ⊔ N) * Nat.card (H ⊓ N : Subgroup G) = Nat.card N := by
    have h1 := H.relIndex_mul_card (H ⊔ N)
    have h2 := N.relIndex_mul_card (H ⊔ N)
    rw [inf_of_le_left le_sup_left] at h1
    rw [inf_of_le_left le_sup_right, relIndex_sup_right] at h2
    have h3 := N.relIndex_mul_card H
    rw [inf_comm] at h3
    -- Cancel the common positive index of H ∩ N in H.
    apply Nat.eq_of_mul_eq_mul_left (show 0 < N.relIndex H from (N.subgroupOf H).index_pos)
    rw [mul_left_comm, h3, h1, h2]
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp hn
  have hd : H.relIndex (H ⊔ N) ∣ p ^ a := dvd_of_mul_right_eq _ (hprod.trans ha)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hjp : j ≠ 0 := by
    intro he
    rw [he,pow_zero] at hj
    exact hne (le_sup_right.trans (Subgroup.relIndex_eq_one.mp hj))
  have hfac := Subgroup.relIndex_mul_index (show H ≤ H ⊔ N from le_sup_left)
  rw [hj] at hfac
  rw [← hfac, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (H ⊔ N).index_ne_zero,
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul]
  omega

omit [Finite G] in
theorem lift_quotient (H N : Subgroup G) [N.Normal] {r : ℕ}
    {x : Fin r → G ⧸ N} (hx : Relative (H.map (QuotientGroup.mk' N)) ⊤ x) :
    ∃ f : Fin r → G, Relative (H ⊔ N) ⊤ f := by
  let q := QuotientGroup.mk' N
  choose f hf using fun i => QuotientGroup.mk'_surjective N (x i)
  refine ⟨f, fun _ => trivial, ?_⟩
  intro U hU hu
  have h := hx.2 (U.map q) (map_mono (le_sup_left.trans hU)) (fun i => ⟨f i, hu i, hf i⟩)
  have hker : q.ker ≤ U := (QuotientGroup.ker_mk' N).le.trans (le_sup_right.trans hU)
  rw [← comap_map_eq_self hker]
  exact fun g _ => h (show q g ∈ (⊤ : Subgroup (G ⧸ N)) from trivial)
end Overgroups
