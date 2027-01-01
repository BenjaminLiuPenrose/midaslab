module

public import Mathlib

@[expose] public section

noncomputable section
namespace PT

/-- Number of elements whose order equals the exponent of the group. -/
def phiG (G : Type) [Group G] : ℕ := Nat.card {x : G // orderOf x = Monoid.exponent G}

end PT
