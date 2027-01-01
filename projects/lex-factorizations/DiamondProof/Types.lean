module

public import DiamondProof.Subgroups

@[expose] public section

/-! # Abelian group types in decreasing exponent order with trailing zeros

The list `[e₁, …, eₙ]` stands for the direct product of cyclic groups
of orders `p ^ eᵢ`. A zero contributes a trivial factor.
-/
namespace Diamonds

/-- An explicit decomposition, peeling off one cyclic factor at a time. -/
def Factors (p : ℕ) : List ℕ → (G : Type) → [AddCommGroup G] → Prop
  | [], G, _ => Subsingleton G
  | a :: t, G, _ => ∃ (K : Type) (_ : AddCommGroup K),
      Nonempty (G ≃+ ZMod (p ^ a) × K) ∧ Factors p t K

/-- The type used to compare abelian groups of order `p ^ n`. -/
def HasType (p n : ℕ) (a : List ℕ) (G : Type) [AddCommGroup G] : Prop :=
  a.length = n ∧ a.sum = n ∧ a.Pairwise (· ≥ ·) ∧ Nat.card G = p ^ n ∧ Factors p a G

def earlier : List ℕ := [2,2,2,0,0,0]
def later : List ℕ := [3,1,1,1,0,0]

theorem ordered : List.Lex (· < ·) earlier later := List.Lex.rel (by decide : 2 < 3)

private theorem zeroTail (n : ℕ) : Factors 2 (List.replicate n 0) (ZMod 1) := by
  induction n with
  | zero => exact (inferInstance : Subsingleton (ZMod 1))
  | succ n ih =>
    rw [List.replicate_succ, Factors]
    exact ⟨ZMod 1, inferInstance, ⟨AddEquiv.prodUnique.symm⟩, ih⟩

theorem typeA : HasType 2 6 earlier groupA := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · simp [groupA]
  · refine ⟨ZMod 4 × ZMod 4, inferInstance, ⟨AddEquiv.refl _⟩, ?_⟩
    refine ⟨ZMod 4, inferInstance, ⟨AddEquiv.refl _⟩, ?_⟩
    exact ⟨ZMod 1, inferInstance, ⟨AddEquiv.prodUnique.symm⟩, zeroTail 3⟩

theorem typeB : HasType 2 6 later groupB := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · simp [groupB]
  · refine ⟨ZMod 2 × ZMod 2 × ZMod 2, inferInstance, ⟨AddEquiv.refl _⟩, ?_⟩
    refine ⟨ZMod 2 × ZMod 2, inferInstance, ⟨AddEquiv.refl _⟩, ?_⟩
    refine ⟨ZMod 2, inferInstance, ⟨AddEquiv.refl _⟩, ?_⟩
    exact ⟨ZMod 1, inferInstance, ⟨AddEquiv.prodUnique.symm⟩, zeroTail 2⟩

end Diamonds
