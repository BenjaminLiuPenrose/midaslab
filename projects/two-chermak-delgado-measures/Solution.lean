module

public import MeasureProof.Necessity
public import MeasureProof.Examples

public section

namespace CD

/-- Tărnăuceanu, Problem 1 (JAA 2020, p. 2050088-6). -/
theorem orders (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = p ^ n ∧ Two G) ↔ Odd n := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨G, g, fg, e, h⟩
    exact necessity e hn h
  · rintro ⟨d, rfl⟩
    exact ⟨Heis p d, inferInstance, inferInstance, Heis.size, Heis.example_two⟩

end CD
