module
public import IntervalProof.CosetTest

@[expose] public section
namespace TwoIntervals
open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] {X M N P : Subgroup G} {p : ℕ}

/-- Maximal within S subject to omitting every conjugate of N. -/
def Frontier (S : Sylow p G) (N P : Subgroup G) : Prop :=
  Maximal (fun Q : Subgroup G => Q ≤ S.toSubgroup ∧ ¬ Below N Q) P

/-- A permutation test on subsets of each of the indicated coset spaces. -/
def Passes (S : Sylow p G) (M N : Subgroup G) : Prop :=
  ∀ P : Subgroup G, Frontier S N P →
    ∀ T : Set (G ⧸ P), Nat.card T ∣ Nat.card G → ¬ p ∣ Nat.card T →
      ∃ z : G ⧸ M, stabilizer G T ≤ stabilizer G z

variable [Finite G] [Fact p.Prime]

theorem cofinal (S : Sylow p G) (hX : IsPGroup p X) (h : ¬ Below N X) :
    ∃ P : Subgroup G, Frontier S N P ∧ Below X P := by
  obtain ⟨R, hR⟩ := hX.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G R S
  let U := X.map (MulAut.conj g).toMonoidHom
  have hU : U ≤ S.toSubgroup := by
    rw [← hg, Sylow.coe_subgroup_smul]
    exact Subgroup.map_mono hR
  have hfree : ¬ Below N U := by
    intro hb
    apply h (hb.trans ?_)
    refine ⟨g⁻¹, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    change g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ ∈ X
    simpa [mul_assoc] using hy
  let D := {Q : Subgroup G | U ≤ Q ∧ Q ≤ S.toSubgroup ∧ ¬ Below N Q}
  obtain ⟨P, ⟨hUP, hP⟩, hmax⟩ := D.toFinite.exists_maximal ⟨U, le_rfl, hU, hfree⟩
  refine ⟨P, ⟨hP, fun Q hQ hpq => hmax ⟨hUP.trans hpq, hQ⟩ hpq⟩, g, ?_⟩
  exact fun x hx => hUP (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)

theorem orbit_witness (S : Sylow p G) (h : ¬ Below N X) :
    ∃ P : Subgroup G, Frontier S N P ∧ ∃ T : Set (G ⧸ P),
      Nat.card T ∣ Nat.card G ∧ ¬ p ∣ Nat.card T ∧ X ≤ stabilizer G T := by
  let Q : Sylow p X := Classical.arbitrary _
  let A := Q.toSubgroup.map X.subtype
  have hA : A ≤ X := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
    exact y.property
  obtain ⟨P, hP, hb⟩ := cofinal S (Q.isPGroup.map X.subtype)
    (show ¬ Below N A from fun k => h (k.trans (of_le hA)))
  obtain ⟨z, hz⟩ := below_iff.mp hb
  have hq : Q.toSubgroup ≤ stabilizer X z := by
    intro x hx
    exact hz (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
  have hd : Nat.card (orbit X z) ∣ Q.toSubgroup.index := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer X z)]
    exact index_dvd_of_le hq
  refine ⟨P, hP, orbit X z, hd.trans (Q.toSubgroup.index_dvd_card.trans
    X.card_subgroup_dvd_card), fun k => Q.not_dvd_index (k.trans hd), ?_⟩
  intro x hx
  apply mem_stabilizer_iff.mpr
  exact smul_orbit (⟨x, hx⟩ : X) z

theorem test_iff (S : Sylow p G) (hn : IsPGroup p N) :
    Covers M N ↔ Passes S M N := by
  constructor
  · intro h P hP T _ ht
    exact below_iff.mp ((h _).resolve_right fun k => hP.1.2 (stabilize_forces hn ht k))
  · intro h X
    apply or_iff_not_imp_right.mpr
    intro ha
    obtain ⟨P, hP, T, hd, ht, hs⟩ := orbit_witness S ha
    obtain ⟨z, hz⟩ := h P hP T hd ht
    exact below_iff.mpr ⟨z, hs.trans hz⟩

end TwoIntervals
