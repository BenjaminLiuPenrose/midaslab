module

public import CsdProof.Setup

@[expose] public section

namespace Csd.Family

/-- Full inverse images, subgroups inside the central kernel of the action,
and graphs with an active projection and a choice of complement. -/
abbrev Param (p n : ℕ) := Subgroup (V n) ⊕ ({B : Subgroup (V n) // ¬ active B} ⊕
    (ZMod p × {B : Subgroup (V n) // active B}))

/-- Cyclicity in the three parts of the parametrization. -/
def ok {p n : ℕ} : Param p n → Prop
  | .inl B => ¬ active B ∧ IsCyclic B
  | .inr (.inl B) => IsCyclic B.val
  | .inr (.inr (_, B)) => IsCyclic B.val

/-- Two active graphs must use the same complement to permute. -/
def compat {p n : ℕ} : Param p n → Param p n → Prop
  | .inr (.inr (i, _)), .inr (.inr (j, _)) => i = j
  | _, _ => True

end Csd.Family
