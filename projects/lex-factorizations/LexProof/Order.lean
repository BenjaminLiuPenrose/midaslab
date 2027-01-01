module
public import LexProof.Base

@[expose] public section

namespace LexCount

/- A shared set bit records a proper mask containing both inputs. -/
private theorem hit_pair (x y z : ℕ) :
    (hit x z && hit y z) = false ↔ ((x &&& z) = x → (y &&& z) = y → z = full) := by
  by_cases hf : z = full
  · simp [hf, hit]
  by_cases hx : (x &&& z) = x
  · by_cases hy : (y &&& z) = y <;> simp [hit, hf, hx, hy]
  · simp [hit, hf, hx]

private theorem code_zero (ms : List ℕ) (x y : ℕ) :
    code ms x &&& code ms y = 0 ↔
      ∀ z ∈ ms, (x &&& z) = x → (y &&& z) = y → z = full := by
  induction ms with
  | nil => simp [code]
  | cons z ms ih =>
    change Nat.bit (hit x z) (code ms x) &&& Nat.bit (hit y z) (code ms y) = 0 ↔ _
    rw [Nat.land_bit, Nat.bit_eq_zero_iff, ih, hit_pair, and_comm, List.forall_mem_cons]

/-- In an abelian group, an ordered pair of subgroups factors the group
    exactly when it has no common proper upper bound. The order test for
    subgroup masks turns that criterion into a bitwise disjointness test. -/
theorem count_card {G : Type} [AddCommGroup G] (ms : List ℕ) (hf : full ∈ ms)
    (hb : ∀ x ∈ ms, x &&& full = x)
    (e : AddSubgroup G ≃ {m : ℕ // m ∈ ms})
    (he : ∀ x y, x ≤ y ↔ (e x).val &&& (e y).val = (e x).val) :
    count G = Nat.card {r : {m : ℕ // m ∈ ms} × {m : ℕ // m ∈ ms} //
      code ms r.1.val &&& code ms r.2.val = 0} := by
  have ht : (e ⊤).val = full := by
    obtain ⟨U, hU⟩ := e.surjective ⟨full, hf⟩
    have htop : ⊤ ≤ U := (he _ _).mpr (by rw [hU]; exact hb _ (e ⊤).property)
    rw [← top_unique htop, hU]
  unfold count
  refine Nat.card_congr ((e.prodCongr e).subtypeEquiv ?_)
  rintro ⟨H, K⟩
  change (∀ x : G, ∃ h ∈ H, ∃ k ∈ K, h + k = x) ↔
    code ms (e H).val &&& code ms (e K).val = 0
  simp only [← AddSubgroup.mem_sup, ← AddSubgroup.eq_top_iff', code_zero]
  constructor
  · intro h z hz hx hy
    obtain ⟨U, hU⟩ := e.surjective ⟨z, hz⟩
    have hh : H ≤ U := (he _ _).mpr (by rw [hU]; exact hx)
    have hk : K ≤ U := (he _ _).mpr (by rw [hU]; exact hy)
    have htop := sup_le hh hk
    rw [h] at htop
    rw [top_unique htop] at hU
    exact (congrArg Subtype.val hU).symm.trans ht
  · intro h
    have hm := h _ (e (H ⊔ K)).property
      ((he _ _).mp le_sup_left) ((he _ _).mp le_sup_right)
    exact e.injective (Subtype.ext (hm.trans ht.symm))

end LexCount
