module
public import SquareProof.Graphs

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


variable (G H : Type*) [CommGroup G] [Finite G] [IsCyclic G]
  [CommGroup H] [Finite H] [IsCyclic H]

omit [Finite G] in
theorem homCount :
    Nat.card (G →* H) = Nat.gcd (Nat.card H) (Nat.card G) := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := G)
  let f : (G →* H) → (powMonoidHom (Nat.card G) : H →* H).ker :=
    fun g => ⟨g x, by
      change (g x) ^ Nat.card G = 1
      rw [← map_pow, pow_card_eq_one', map_one]⟩
  rw [← IsCyclic.card_powMonoidHom_ker]
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · exact fun g h he => (MonoidHom.eq_iff_eq_on_generator hx g h).mpr (congrArg Subtype.val he)
  · intro y
    have hy : orderOf y.val ∣ orderOf x := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hx, orderOf_dvd_iff_pow_eq_one]
      exact y.property
    exact ⟨monoidHomOfForallMemZpowers hx hy, Subtype.ext
      (monoidHomOfForallMemZpowers_apply_gen hx hy)⟩

theorem subgroupOfSize {d : ℕ} (h : d ∣ Nat.card G) :
    ∃ A : Subgroup G, Nat.card A = d := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨e,he⟩ := h
  have ep : 0 < e := Nat.pos_of_dvd_of_pos (show e ∣ Nat.card G by rw [he]; exact dvd_mul_left _ _) Nat.card_pos
  refine ⟨zpowers (x^e), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd ep.ne' (by rw [hx,he]; exact dvd_mul_left _ _),
    hx,he,Nat.mul_div_cancel _ ep]

variable {G}
theorem bySize {A B : Subgroup G} (h : Nat.card A = Nat.card B) : A = B :=
  le_antisymm (IsCyclic.subgroup_le_iff_card_dvd.mpr h.dvd)
    (IsCyclic.subgroup_le_iff_card_dvd.mpr h.symm.dvd)

abbrev Piece (G : Type*) [CommGroup G] (a b : ℕ) :=
  {S : Subgroup (G × G) // Nat.card (left S) = a ∧ Nat.card (vert S) = b}

variable (G)
theorem pieceCount {a b i : ℕ} (ha : a ∣ Nat.card G) (hb : b*i = Nat.card G) :
    Nat.card (Piece G a b) = Nat.gcd i a := by
  obtain ⟨A,hA⟩ := subgroupOfSize G ha
  obtain ⟨B,hB⟩ := subgroupOfSize G (show b ∣ Nat.card G from ⟨i,hb.symm⟩)
  have hi : Nat.card (G ⧸ B) = i := by
    rw [← B.index_eq_card]
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
    rw [B.card_mul_index,hB,hb]
  have e : Piece G a b ≃ Layer A B := Equiv.subtypeEquivRight fun S => by
    exact ⟨fun h => ⟨bySize (h.1.trans hA.symm),bySize (h.2.trans hB.symm)⟩,
      fun h => by rw [h.1,h.2,hA,hB]; simp⟩
  rw [Nat.card_congr e, ← Nat.card_congr (graphEquiv A B),homCount,hi,hA]

end
end Square
