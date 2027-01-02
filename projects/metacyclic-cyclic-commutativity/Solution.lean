module
public import MetacyclicProof.Coordinates

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] [Finite Q] (f : G →* Q) {c : Q}

def flag (z w : Row f c) : ℚ :=
  let d := Nat.gcd z.1.val w.1.val
  if fast f z.2.val w.2.val (z.2.val ^ (z.1.val/d)) (w.2.val ^ (w.1.val/d)) then 1 else 0

variable [Fintype G]

def value (c : Q) : ℚ :=
  (∑ z : Row f c, coeff f z * ∑ w : Row f c, coeff f w * flag f z w) /
    (∑ z : Row f c, coeff f z)^2

variable [IsCyclic f.ker] [IsCyclic Q]

theorem flag_eq (hc : orderOf c = Nat.card Q) (z w : Row f c) :
    flag f z w = if Perm (zpowers z.2.val) (zpowers w.2.val) then 1 else 0 := by
  unfold flag
  simp only [← powers f (align_rows f hc z w)]

theorem formula (hc : orderOf c = Nat.card Q) : csd G = value f c := by
  let _ := Fintype.ofFinite Q
  let u := fun A B : Cyc G => if Perm A.val B.val then (1:ℚ) else 0
  have den : (∑ z : Row f c, coeff f z) = (Nat.card (Cyc G) : ℚ) := by
    have e := reduced f c hc (fun _ => 1)
    simp only [mul_one] at e
    exact e.trans denominator
  unfold csd value
  rw [den,← numerator]
  congr 1
  symm
  calc
    _ = ∑ z : Row f c, coeff f z *
        ∑ y : G, weight y * u (generated G z.2.val) (generated G y) := by
      apply Finset.sum_congr rfl
      intro z _
      simp_rw [flag_eq f hc]
      exact congrArg (coeff f z * ·) (reduced f c hc (u (generated G z.2.val)))
    _ = _ := reduced f c hc (fun A => ∑ y : G, weight y * u A (generated G y))

theorem metacyclic (N : Subgroup G) [N.Normal] [IsCyclic N] [IsCyclic (G ⧸ N)] :
    ∃ g : G ⧸ N, orderOf g = Nat.card (G ⧸ N) ∧ csd G = value (QuotientGroup.mk' N) g := by
  have : IsCyclic (QuotientGroup.mk' N).ker := by rw [QuotientGroup.ker_mk']; infer_instance
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=G ⧸ N)
  exact ⟨g,hg,formula (QuotientGroup.mk' N) hg⟩

end
end MetaCsd
