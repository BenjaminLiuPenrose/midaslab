module

public import PTProof.Affine
public import PTProof.Small
public import PTProof.Criterion

@[expose] public section

/-!
Tărnăuceanu, Perfect totient groups (2025), p. 68.
Three witnesses, including one abelian group and a nonabelian nilpotent group.
The assertions here do not claim that the orders are minimal.
-/

namespace PT

theorem small_nilpotent : Group.IsNilpotent SmallExample := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 SmallCore := IsPGroup.of_card (n := 6) core_card
  let : Group.IsNilpotent SmallCore := hp.isNilpotent
  unfold SmallExample
  infer_instance

/-- Affirmative answer to the original existence question. -/
theorem answer : ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ IsCyclic G ∧
    PTGroup G ∧ ¬ PTNumber (Nat.card G) :=
  ⟨AbelianExample, inferInstance, inferInstance, abelian_example⟩

theorem abelian_answer : ∃ (G : Type) (_ : CommGroup G), Finite G ∧
    Nat.card G = 349695 ∧ ¬ IsCyclic G ∧ PTGroup G ∧ ¬ PTNumber (Nat.card G) :=
  ⟨AbelianExample, inferInstance, inferInstance, abelian_data.1, abelian_example⟩

theorem nilpotent_answer : ∃ (G : Type) (_ : Group G), Finite G ∧
    Group.IsNilpotent G ∧ Nat.card G = 8019 ∧ ¬ IsMulCommutative G ∧
    PTGroup G ∧ ¬ PTNumber (Nat.card G) :=
  ⟨SmallExample, inferInstance, inferInstance, small_nilpotent, small_example⟩

end PT
