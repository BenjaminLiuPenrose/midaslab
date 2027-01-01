module

public import CsdProof.Base

@[expose] public section

namespace Csd.Family

/-- The first cyclic factor has order at least four. -/
abbrev V (n : ℕ) := Multiplicative (ZMod (2^(n+2)) × ZMod 4 × ZMod 2)

def odd {n : ℕ} (a : V n) : Prop := a.toAdd.1.val % 2 = 1

def active {n : ℕ} (B : Subgroup (V n)) : Prop := ∃ a ∈ B, odd a

end Csd.Family
