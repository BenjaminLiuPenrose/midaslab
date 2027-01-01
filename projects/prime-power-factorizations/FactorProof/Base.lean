module

public import Mathlib

@[expose] public section

noncomputable section
namespace Factor

variable {G Q : Type} [Group G] [Group Q]

def Covers (H K : Subgroup G) : Prop :=
  ∀ x : G, ∃ h ∈ H, ∃ k ∈ K, h * k = x

abbrev Pairs (G : Type) [Group G] :=
  {r : Subgroup G × Subgroup G // Covers r.1 r.2}

abbrev Sec (q : G →* Q) (A : Subgroup Q) :=
  {s : A →* G // ∀ a, q (s a) = (a : Q)}

def res {q : G →* Q} {A T : Subgroup Q} (h : T ≤ A) (s : Sec q A) : Sec q T :=
  ⟨s.val.comp (Subgroup.inclusion h), fun a => s.property (Subgroup.inclusion h a)⟩

def Good {q : G →* Q} {A B : Subgroup Q} :
    Option (Sec q A) → Option (Sec q B) → Prop
  | some s, some t => res (inf_le_left : A ⊓ B ≤ A) s ≠ res inf_le_right t
  | _, _ => True

abbrev Choices (q : G →* Q) (A B : Subgroup Q) :=
  {r : Option (Sec q A) × Option (Sec q B) // Good r.1 r.2}

def liftSize {q : G →* Q} {A : Subgroup Q} (s : Option (Sec q A)) : ℕ :=
  match s with
  | some _ => Nat.card A
  | none => Nat.card A * Nat.card q.ker

abbrev Fiber (q : G →* Q) (A B : Subgroup Q) :=
  {r : Pairs G // r.val.1.map q = A ∧ r.val.2.map q = B}

abbrev Cp (p : ℕ) := Multiplicative (ZMod p)
abbrev proj (p : ℕ) (E : Type) [Group E] : E × Cp p →* E := MonoidHom.fst _ _

end Factor

namespace Factor
instance secFinite {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
    (q : G →* Q) (A : Subgroup Q) : Finite (Sec q A) :=
  Finite.of_injective (fun s : Sec q A => (s.val : A → G)) (by
    intro x y h
    exact Subtype.ext (MonoidHom.ext (congrFun h)))
end Factor
