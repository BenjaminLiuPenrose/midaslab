module

public import CyclicProof.Elementary

@[expose] public section

/-! Counts of subgroups by order, with the two singleton layers separated. -/

noncomputable section
namespace CyclicProof

variable {G : Type} [Group G] [Finite G] {E : Type} [CommGroup E] [Finite E] {p n k : ℕ}

private theorem all_layers (hp : p.Prime) (hg : Nat.card G = p ^ n) :
    Nat.card (Subgroup G) = ∑ i ∈ Finset.range (n + 1), Nat.card (layer G (p ^ i)) := by
  let f : (Σ i : Fin (n + 1), layer G (p ^ i.val)) → Subgroup G := fun z => z.2.val
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨i, A, hA⟩ ⟨j, B, hB⟩ h
      change A = B at h
      subst B
      have he : i = j :=
        Fin.ext (Nat.pow_right_injective hp.two_le
          ((show Nat.card A = p ^ i.val from hA).symm.trans hB))
      subst j
      rfl
    · intro A
      have hd : Nat.card A ∣ p ^ n := hg ▸ A.card_subgroup_dvd_card
      obtain ⟨i, hi, hA⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨⟨⟨i, Nat.lt_succ_of_le hi⟩, A, hA⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun i => Nat.card (layer G (p ^ i))) (n + 1)

/-- Remove the trivial subgroup, the full group and the layer of order p. -/
theorem layer_sum (hp : p.Prime) (hg : Nat.card G = p ^ n) (hn : 2 ≤ n) :
    Nat.card (Subgroup G) = 2 + Nat.card (layer G p) +
      ∑ k ∈ Finset.Ico 2 n, Nat.card (layer G (p ^ k)) := by
  have hbot : layer G 1 = {⊥} := by
    ext H
    exact Subgroup.card_eq_one
  have htop : layer G (p ^ n) = {⊤} := by
    rw [← hg]
    ext H
    exact H.card_eq_iff_eq_top
  rw [all_layers hp hg, Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hn,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hbot, htop,
    Nat.card_coe_set_eq ({⊥} : Set (Subgroup G)), Set.ncard_singleton,
    Nat.card_coe_set_eq ({⊤} : Set (Subgroup G)), Set.ncard_singleton]
  omega

/-- Each layer is bounded by its elementary abelian counterpart. -/
theorem layer_le (hp : p.Prime) (hg : Nat.card G = p ^ n) (hE : Nat.card E = p ^ n)
    (he : elem p E) (hk : k ≤ n) :
    Nat.card (layer G (p ^ k)) ≤ Nat.card (layer E (p ^ k)) := by
  have h := above_le (a := 0) hp hg hE he ⊥ ⊥ (by simp) (by simp) hk
  simpa only [above, bot_le, true_and, layer] using h

end CyclicProof
