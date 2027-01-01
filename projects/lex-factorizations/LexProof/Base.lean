module
public import Mathlib
public import DiamondProof.Masks

@[expose] public section
namespace LexCount

def full : ℕ := 18446744073709551615

def hit (x z : ℕ) : Bool := z != full && (x &&& z) == x

def code (ms : List ℕ) (x : ℕ) : ℕ :=
  ms.foldr (fun z n => Nat.bit (hit x z) n) 0

def tally (l : List ℕ) : ℕ :=
  (l.map (fun x => l.countP (fun y => (x &&& y) == 0))).sum

def result (ms : List ℕ) : ℕ := tally (ms.map (code ms))

noncomputable def count (G : Type) [AddCommGroup G] : ℕ :=
  Nat.card {r : AddSubgroup G × AddSubgroup G //
    ∀ x : G, ∃ h ∈ r.1, ∃ k ∈ r.2, h + k = x}

end LexCount
