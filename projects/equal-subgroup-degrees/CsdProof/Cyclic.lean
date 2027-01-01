module

public import CsdProof.Group

@[expose] public section

namespace Csd.Family

variable {p n : ℕ}

/-- The projection onto the second coordinate inverts the graph parametrization. -/
theorem graph_cyclic (i : ZMod p) (B : Subgroup (V n)) : IsCyclic (graph i B) ↔ IsCyclic B := by
  have hin : Function.Injective (lift (n := n) i) := fun _ _ h => congrArg W.a h
  exact (B.equivMapOfInjective (lift (n := n) i) hin).isCyclic.symm

/-- In a cyclic full inverse image, no element can invert the kernel of odd prime order. -/
private theorem inactive_of_cyclic (hp : 2 < p) (B : Subgroup (V n)) (h : IsCyclic (full (p := p) B)) : ¬ active B := by
  rintro ⟨a, ha, ho⟩
  let v : full (p := p) B := ⟨⟨0, a⟩, mem_full.mpr ha⟩
  let w : full (p := p) B := ⟨u, mem_full.mpr B.one_mem⟩
  have eq := congrArg (fun z : full (p := p) B => z.val.x) (IsCyclic.commGroup.mul_comm v w)
  change (0 : ZMod p) + (if odd a then -(1 : ZMod p) else 1) =
    1 + (if odd (1 : V n) then -(0 : ZMod p) else 0) at eq
  simp only [ite_eq_left ho, ite_eq_right not_odd_one, zero_add, add_zero] at eq
  rw [ZMod.neg_one_eq_one_iff] at eq
  omega

/-- If the action is trivial on B, the full inverse image is a direct product. -/
private def inactiveEquiv (B : Subgroup (V n)) (h : ¬ active B) :
    full (p := p) B ≃* Multiplicative (ZMod p) × B where
  toFun v := (Multiplicative.ofAdd v.val.x, ⟨v.val.a, mem_full.mp v.property⟩)
  invFun t := ⟨⟨t.1.toAdd, t.2.val⟩, mem_full.mpr t.2.property⟩
  map_mul' v w := by
    have he : ¬ odd v.val.a := fun hv => h ⟨_, mem_full.mp v.property, hv⟩
    apply Prod.ext
    · change Multiplicative.ofAdd (v.val * w.val).x = Multiplicative.ofAdd (v.val.x + w.val.x)
      rw [mul_x, ite_eq_right he]
    · rfl

theorem full_cyclic [Fact p.Prime] (hp : 2 < p) (B : Subgroup (V n)) : IsCyclic (full (p := p) B) ↔ ¬ active B ∧ IsCyclic B := by
  by_cases h : active B
  · exact iff_of_false (fun hc => inactive_of_cyclic hp B hc h) (fun ht => ht.1 h)
  rw [(inactiveEquiv (p := p) B h).isCyclic, Group.isCyclic_prod_iff]
  have co : (Nat.card (Multiplicative (ZMod p))).Coprime (Nat.card B) := by
    apply Nat.Coprime.of_dvd_right B.card_subgroup_dvd_card
    change (Nat.card (ZMod p)).Coprime (Nat.card (V n))
    rw [Nat.card_zmod]
    exact coprime_V hp n
  exact ⟨fun ht => ⟨h,ht.2.1⟩,fun ht => ⟨inferInstance,ht.2,co⟩⟩

end Csd.Family
