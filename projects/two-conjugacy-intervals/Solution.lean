module
public import IntervalProof.Endpoints

@[expose] public section
namespace TwoIntervals
open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {N M : Subgroup G}

theorem relocate [Fact p.Prime] (S : Sylow p G) (hn : Nat.card N = p)
    (hN : N ≠ ⊤) (hc : Covers M N) :
    ∃ A : Subgroup G, A ≤ S.toSubgroup ∧ A ≠ ⊤ ∧ Nat.card A = p ∧ Passes S M A := by
  have hu : IsPGroup p N := IsPGroup.of_card (n := 1) (by rw [hn, pow_one])
  obtain ⟨R, hR⟩ := hu.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G R S
  let A := N.map (MulAut.conj g).toMonoidHom
  have hA : A ≤ S.toSubgroup := by
    rw [← hg, Sylow.coe_subgroup_smul]
    exact Subgroup.map_mono hR
  have hk : Below A N := by
    refine ⟨g⁻¹, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    change g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ ∈ N
    simpa [mul_assoc] using hy
  have ht : A ≠ ⊤ := by
    intro e
    have hd := hk.index_dvd
    rw [e, index_top] at hd
    exact hN (index_eq_one.mp (Nat.eq_one_of_dvd_one hd))
  have he : Nat.card A = p :=
    (card_map_of_injective (K := N) (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).injective).trans hn
  refine ⟨A, hA, ht, he, (test_iff S (S.isPGroup.to_le hA)).mp ?_⟩
  exact fun X => (hc X).imp_right hk.trans

/-- Tărnăuceanu's class C, using a single Sylow subgroup at the prime being tested.
The universal quantifier allows any choice of that Sylow subgroup. -/
theorem classification :
    InClass G ↔ ∃ (p : ℕ) (M : Subgroup G), p.Prime ∧ M ≠ ⊥ ∧ IsCoatom M ∧
      (∃ a : ℕ, M.index = p ^ a) ∧ ∀ S : Sylow p G, ∃ N : Subgroup G,
        N ≤ S.toSubgroup ∧ N ≠ ⊤ ∧ Nat.card N = p ∧ Passes S M N := by
  constructor
  · intro h
    obtain ⟨p, M, N, hp, hm, hM, ha, hN, hn, hc⟩ := endpoints h
    let factP : Fact p.Prime := ⟨hp⟩
    exact ⟨p, M, hp, hm, hM, ha, fun S => relocate S hn hN hc⟩
  · rintro ⟨p, M, hp, hm, hM, _, h⟩
    let factP : Fact p.Prime := ⟨hp⟩
    let S : Sylow p G := Classical.arbitrary _
    obtain ⟨N, hNS, hN, hn, ht⟩ := h S
    have hne : N ≠ ⊥ := (one_lt_card_iff_ne_bot N).mp (hn.symm ▸ hp.one_lt)
    exact ⟨M, N, hm, hM.ne_top, hne, hN, (test_iff S (S.isPGroup.to_le hNS)).mpr ht⟩

/-- The subgroups produced by the permutation construction. -/
def Produced (S : Sylow p G) (N X : Subgroup G) : Prop :=
  ∃ P : Subgroup G, Frontier S N P ∧ ∃ T : Set (G ⧸ P),
    Nat.card T ∣ Nat.card G ∧ ¬ p ∣ Nat.card T ∧ X = stabilizer G T

theorem maximal_avoiding [Fact p.Prime] (S : Sylow p G) (hn : IsPGroup p N)
    (X : Subgroup G) :
    Maximal (fun Y => ¬ Below N Y) X ↔ Maximal (Produced S N) X := by
  have sound (Y : Subgroup G) (h : Produced S N Y) : ¬ Below N Y := by
    obtain ⟨P, hP, T, _, ht, rfl⟩ := h
    exact fun k => hP.1.2 (stabilize_forces hn ht k)
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨P, hP, T, hd, ht, hs⟩ := orbit_witness S h
    have hy : Produced S N (stabilizer G T) := ⟨P, hP, T, hd, ht, rfl⟩
    exact ⟨⟨P, hP, T, hd, ht, le_antisymm hs (hm (sound _ hy) hs)⟩,
      fun Y hY => hm (sound Y hY)⟩
  · rintro ⟨h, hm⟩
    refine ⟨sound X h, ?_⟩
    intro Y hY hXY
    obtain ⟨P, hP, T, hd, ht, hs⟩ := orbit_witness S hY
    have hz : Produced S N (stabilizer G T) := ⟨P, hP, T, hd, ht, rfl⟩
    exact hs.trans (hm hz (hXY.trans hs))

end TwoIntervals
