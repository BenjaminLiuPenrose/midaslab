module

public import Mathlib

@[expose] public section

namespace Gap

open scoped Pointwise Classical

variable {G : Type} [Group G]

def Perm (X Y : Subgroup G) : Prop := (X : Set G) * (Y : Set G) = (Y : Set G) * (X : Set G)

def Good (X : Subgroup G) : Prop := ∀ Y : Subgroup G, IsCyclic Y → Perm X Y

def AllGood (H : Subgroup G) : Prop := ∀ X ≤ H, IsCyclic X → Good X

variable [Fintype (Subgroup G)]

noncomputable def cyc (H : Subgroup G) : Finset (Subgroup G) :=
  Finset.univ.filter (fun X : Subgroup G => X ≤ H ∧ IsCyclic X)

@[simp] theorem mem_cyc {X H : Subgroup G} : X ∈ cyc H ↔ X ≤ H ∧ IsCyclic X := by simp [cyc]

noncomputable def D (w : Subgroup G → ℚ) (H : Subgroup G) : ℚ :=
  ∑ X ∈ cyc H, (1 - w X)

structure Rules (w : Subgroup G → ℚ) : Prop where
  good : ∀ X : Subgroup G, IsCyclic X → Good X → w X = 0
  bad : ∀ X : Subgroup G, IsCyclic X → ¬ Good X → 0 < w X
  total : ∀ H : Subgroup G, ¬ AllGood H → D w H = 0
  conj : ∀ g : G, ∀ X : Subgroup G, w (X.map (MulAut.conj g).toMonoidHom) = w X
  proper : ∀ {p : ℕ} [Fact p.Prime] {A B : Subgroup G}, IsPGroup p B → IsCyclic B → A < B → Good A
  maximal : ∀ {p : ℕ} [Fact p.Prime] {A : Subgroup G}, IsPGroup p A → IsCyclic A → ¬ Good A → w A = (cyc A).card

end Gap
