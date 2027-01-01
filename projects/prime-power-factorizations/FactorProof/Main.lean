module

public import FactorProof.Compare
public import FactorProof.Induction
public import FactorProof.Exact
public import FactorProof.Split

@[expose] public section

noncomputable section
namespace Factor

/-- Ordered factorizations of G by two subgroups, with arbitrary intersection. -/
abbrev F₂ (G : Type) [Group G] : ℕ := Nat.card (Pairs G)

variable {p n : ℕ} [Fact p.Prime]

/-- Strong version. The injection preserves the orders of the two factors separately. -/
theorem size_preserving (G : Type) [Group G] [Finite G] (h : Nat.card G = p ^ n) :
    Dom G (Fin n → Cp p) :=
  by_order p step G h

/-- Tărnăuceanu, Ars Combinatoria 128, Conjecture 6. -/
theorem conjecture_six (G : Type) [Group G] [Finite G] (h : Nat.card G = p ^ n) :
    F₂ G ≤ F₂ (Fin n → Cp p) := by
  obtain ⟨i,_⟩ := size_preserving G h
  exact Nat.card_le_card_of_injective i i.injective

/-- Lift a prescribed pair in the split model, keeping the first factor small. -/
private theorem thin_lift (p : ℕ) [Fact p.Prime] {E : Type} [CommGroup E] [Finite E]
    (r : Pairs E) : ∃ y : Pairs (E × Cp p),
    down (proj p E) (proj_onto p E) y = r ∧ Nat.card y.val.1 = Nat.card r.val.1 := by
  have hp : (Nat.card (proj p E).ker).Prime := by rw [proj_card]; exact Fact.out
  obtain ⟨d,hd⟩ := fiber_equiv (proj_onto p E) hp
    (by rw [Subgroup.center_eq_top]; exact le_top) _ _ r.property
  let s : Sec (proj p E) r.val.1 := ⟨r.val.1.subtype.prod 1, fun _ => rfl⟩
  let x : Choices (proj p E) r.val.1 r.val.2 := ⟨(some s, none), trivial⟩
  exact ⟨(d x).val, Subtype.ext (Prod.ext (d x).property.1 (d x).property.2), (hd x).1⟩

private theorem reflect_equality {G Q E : Type} [Group G] [Group Q] [CommGroup E]
    [Finite G] [Finite Q] [Finite E] (q : G →* Q) (hs : Function.Surjective q)
    (hk : Nat.card q.ker = p) (hz : q.ker ≤ Subgroup.center G)
    (hq : IsPGroup p Q) (he : ∀ x : E, x ^ p = 1) (hn : Nat.card Q = Nat.card E)
    (d : Dom Q E) (eq : F₂ G = F₂ (E × Cp p)) :
    F₂ Q = F₂ E ∧ Nonempty (Sec q ⊤) := by
  obtain ⟨i,hi⟩ := d
  obtain ⟨j,hj⟩ := compare_step q hs hk hz hq he hn i hi
  have bj : Function.Bijective j :=
    (Nat.bijective_iff_injective_and_card j).mpr ⟨j.injective, eq⟩
  have aux (r : Pairs E) :
      ∃ x : Pairs G, i (down q hs x) = r ∧ Nat.card x.val.1 = Nat.card r.val.1 := by
    obtain ⟨y,hy,hc⟩ := thin_lift p r
    obtain ⟨x,rfl⟩ := bj.2 y
    exact ⟨x,(hj x).1.symm.trans hy, (hj x).2.1.trans hc⟩
  constructor
  · apply Nat.card_congr
    refine Equiv.ofBijective i ⟨i.injective, fun r => ?_⟩
    obtain ⟨x,hx,_⟩ := aux r
    exact ⟨_,hx⟩
  · let t : Pairs Q := ⟨(⊤,⊤), fun x => ⟨x,trivial,1,trivial,mul_one x⟩⟩
    obtain ⟨x,hx,hc⟩ := aux (i t)
    have hm : x.val.1.map q = ⊤ :=
      congrArg (fun r : Pairs Q => r.val.1) (i.injective hx)
    exact sec_of_lift q hs hk x.val.1 hm (hc.trans ((hi t).1.symm.trans Subgroup.card_top))

theorem equality_elementary (G : Type) [Group G] [Finite G] (h : Nat.card G = p ^ n)
    (eq : F₂ G = F₂ (Fin n → Cp p)) : Elementary p G := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using h)).1
    exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨Z,hZ,hc⟩ := central_piece p G h
    have : Z.Normal := Subgroup.normal_of_le_center hc
    have hQ := order_quot h hZ
    let q := QuotientGroup.mk' Z
    have hk : Nat.card q.ker = p := by rw [show q.ker = Z from QuotientGroup.ker_mk' Z, hZ]
    have hz : q.ker ≤ Subgroup.center G := by
      rw [show q.ker = Z from QuotientGroup.ker_mk' Z]; exact hc
    obtain ⟨eqQ, ⟨s⟩⟩ := reflect_equality q (QuotientGroup.mk'_surjective Z) hk hz
      (IsPGroup.of_card hQ) (pow_model p n) (hQ.trans (order_model p n).symm)
      (size_preserving _ hQ) (eq.trans (card_pairs_equiv (cons_model p n)).symm)
    have he := ih _ hQ eqQ
    exact split_elementary q hk hz s he.1 he.2

/-- The elementary abelian group is the unique maximizer up to isomorphism. -/
theorem equality_iff (G : Type) [Group G] [Finite G] (h : Nat.card G = p ^ n) :
    F₂ G = F₂ (Fin n → Cp p) ↔ Nonempty (G ≃* (Fin n → Cp p)) :=
  ⟨fun eq => iso_elementary G h (equality_elementary G h eq),
   fun ⟨e⟩ => card_pairs_equiv e⟩

end Factor
