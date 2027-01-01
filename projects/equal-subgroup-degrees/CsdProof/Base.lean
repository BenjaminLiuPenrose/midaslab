module

public import Mathlib

@[expose] public section

namespace Csd

abbrev A := Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)

def odd (a : A) : Prop := a.toAdd.1.val % 2 = 1

def active (B : Subgroup A) : Prop := ∃ a ∈ B, odd a

end Csd
