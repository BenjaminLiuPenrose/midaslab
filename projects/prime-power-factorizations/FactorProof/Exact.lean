module

public import FactorProof.Core

@[expose] public section

namespace Factor

def Elementary (p : ℕ) (G : Type) [Group G] : Prop :=
  (∀ a b : G, a * b = b * a) ∧ (∀ a : G, a ^ p = 1)

private theorem isoVectors {p n : ℕ} [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Finite V] [Module (ZMod p) V] (h : Nat.card V = p ^ n) :
    Nonempty (V ≃+ (Fin n → ZMod p)) := by
  let : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have dim : Module.finrank (ZMod p) V = n := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    have hc' : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hc', h] at hc
    exact hc.symm
  have heq : Module.finrank (ZMod p) V = Module.finrank (ZMod p) (Fin n → ZMod p) := by
    rw [Module.finrank_pi, Fintype.card_fin, dim]
  exact ⟨(LinearEquiv.ofFinrankEq _ _ heq).toAddEquiv⟩

theorem iso_elementary {p n : ℕ} [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (h : Nat.card G = p ^ n) (he : Elementary p G) : Nonempty (G ≃* (Fin n → Cp p)) := by
  let : CommGroup G := CommGroup.mk he.1
  have hz : ∀ x : Additive G, p • x = 0 := fun x => Additive.toMul.injective (he.2 x.toMul)
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule hz
  obtain ⟨e⟩ := isoVectors (Additive G) ((Nat.card_congr Additive.toMul).trans h)
  exact ⟨(AddEquiv.toMultiplicativeRight e).trans
    (MulEquiv.piMultiplicative (fun _ : Fin n => ZMod p))⟩

theorem card_pairs_equiv {G E : Type} [Group G] [Group E] [Finite G] [Finite E]
    (e : G ≃* E) : Nat.card (Pairs G) = Nat.card (Pairs E) := by
  obtain ⟨i, _⟩ := dom_equiv e
  obtain ⟨j, _⟩ := dom_equiv e.symm
  exact le_antisymm (Nat.card_le_card_of_injective i i.injective)
    (Nat.card_le_card_of_injective j j.injective)

end Factor
