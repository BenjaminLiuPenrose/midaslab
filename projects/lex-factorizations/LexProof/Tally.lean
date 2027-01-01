module
public import LexProof.Base

@[expose] public section
namespace LexCount

private theorem count_product (l r : List ℕ) (f : ℕ → ℕ) :
    ((l.map f).map (fun x => (r.map f).countP (fun y => (x &&& y) == 0))).sum =
      (l ×ˢ r).countP (fun z => (f z.1 &&& f z.2) == 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.product_cons, List.countP_append,
      ih, List.countP_map, List.countP_map]
    rfl

/-- Distinct input masks give distinct indexed pairs even if their codes coincide. -/
theorem tally_map_card (ms : List ℕ) (hn : ms.Nodup) (f : ℕ → ℕ) :
    tally (ms.map f) =
      Nat.card {r : {m : ℕ // m ∈ ms} × {m : ℕ // m ∈ ms} // f r.1.val &&& f r.2.val = 0} := by
  let test : ℕ × ℕ → Bool := fun z => (f z.1 &&& f z.2) == 0
  let pairs := (ms ×ˢ ms).filter test
  have hp : pairs.Nodup := List.Nodup.filter test (hn.product hn)
  have mem (x y : ℕ) :
      (x, y) ∈ pairs.toFinset ↔ (x ∈ ms ∧ y ∈ ms) ∧ f x &&& f y = 0 := by
    simp only [pairs, List.mem_toFinset, List.mem_filter, List.mem_product, test, beq_iff_eq]
  let e : ↥pairs.toFinset ≃
      {r : {m : ℕ // m ∈ ms} × {m : ℕ // m ∈ ms} // f r.1.val &&& f r.2.val = 0} :=
    { toFun := fun r =>
        let h := (mem r.val.1 r.val.2).mp r.property
        ⟨(⟨r.val.1, h.1.1⟩, ⟨r.val.2, h.1.2⟩), h.2⟩
      invFun := fun r =>
        ⟨(r.val.1.val, r.val.2.val),
          (mem _ _).mpr ⟨⟨r.val.1.property, r.val.2.property⟩, r.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [tally, count_product, List.countP_eq_length_filter, ← Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hp]

theorem result_card (ms : List ℕ) (hn : ms.Nodup) :
    result ms = Nat.card {r : {m : ℕ // m ∈ ms} × {m : ℕ // m ∈ ms} //
      code ms r.1.val &&& code ms r.2.val = 0} :=
  tally_map_card ms hn (code ms)

end LexCount
