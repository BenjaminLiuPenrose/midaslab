module
public import Mathlib
@[expose] public section
noncomputable section
namespace CyclicProof

abbrev Model (p n : ℕ) := Multiplicative (Fin n → ZMod p)

def layer (G : Type) [Group G] (s : ℕ) : Set (Subgroup G) := {H | Nat.card H = s}

def above {G : Type} [Group G] (A : Subgroup G) (s : ℕ) : Set (Subgroup G) := {H | A ≤ H ∧ Nat.card H = s}

def cycles (G : Type) [Group G] : Set (Subgroup G) := {H | IsCyclic H}

def nontriv (G : Type) [Group G] : Set (Subgroup G) := {H | IsCyclic H ∧ H ≠ ⊥}

def elem (p : ℕ) (G : Type) [Group G] : Prop := ∀ x : G, x ^ p = 1

end CyclicProof
