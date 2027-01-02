module
public import IntervalProof.Frontier

@[expose] public section
namespace TwoIntervals
open Subgroup

variable {G : Type*} [Group G] {X Y M N : Subgroup G} {p : ℕ}

theorem Below.index_dvd (h : Below X Y) : Y.index ∣ X.index := by
  obtain ⟨g, hg⟩ := h
  have hle : X.map (MulAut.conj g).toMonoidHom ≤ Y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact hg x hx
  exact (X.index_map_equiv (MulAut.conj g)) ▸ (index_dvd_of_le hle)

theorem Below.card_dvd (h : Below X Y) : Nat.card X ∣ Nat.card Y := by
  obtain ⟨g, hg⟩ := h
  have hle : X.map (MulAut.conj g).toMonoidHom ≤ Y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact hg x hx
  have := card_dvd_of_le hle
  rwa [card_map_of_injective (MulAut.conj g).injective] at this

variable [Finite G]

theorem prime_index (hp : p.Prime) (hn : Nat.card N = p) (hc : Covers M N) :
    ∃ a : ℕ, M.index = p ^ a := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd index_ne_zero ?_⟩
  intro d hd hdm
  let factD : Fact d.Prime := ⟨hd⟩
  let Q : Sylow d G := Classical.arbitrary _
  have h := (hc Q.toSubgroup).resolve_left
    (fun k => Q.not_dvd_index (hdm.trans k.index_dvd))
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp Q.isPGroup
  have hdv := h.card_dvd
  rw [hn, ha] at hdv
  exact ((Nat.prime_dvd_prime_iff_eq hp hd).mp (hp.dvd_of_dvd_pow hdv)).symm

theorem enlarge (hm : M ≠ ⊤) : ∃ L : Subgroup G, M ≤ L ∧ IsCoatom L := by
  let D := {L : Subgroup G | M ≤ L ∧ L ≠ ⊤}
  obtain ⟨L, ⟨hML, hL⟩, hmax⟩ := D.toFinite.exists_maximal ⟨M, le_rfl, hm⟩
  refine ⟨L, hML, hL, ?_⟩
  intro U hu
  by_contra hne
  exact hu.not_ge (hmax ⟨hML.trans hu.le, hne⟩ hu.le)

theorem endpoints (h : InClass G) :
    ∃ (p : ℕ) (M N : Subgroup G), p.Prime ∧ M ≠ ⊥ ∧ IsCoatom M ∧
      (∃ a : ℕ, M.index = p ^ a) ∧ N ≠ ⊤ ∧ Nat.card N = p ∧ Covers M N := by
  obtain ⟨M, N, hm, hM, hn, hN, hc⟩ := h
  obtain ⟨L, hML, hL⟩ := enlarge hM
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    ((one_lt_card_iff_ne_bot N).mpr hn).ne'
  let factP : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let A := zpowers (x : G)
  have hA : A ≤ N := zpowers_le.mpr x.property
  have he : Nat.card A = p := by rw [show A = zpowers (x : G) from rfl,
    Nat.card_zpowers, Subgroup.orderOf_coe, hx]
  have hk : Covers L A := fun X => (hc X).imp
    (fun u => u.trans (of_le hML)) (fun u => (of_le hA).trans u)
  exact ⟨p, L, A, hp, ne_bot_of_le_ne_bot hm hML, hL, prime_index hp he hk,
    ne_top_of_le_ne_top hN hA, he, hk⟩

end TwoIntervals
