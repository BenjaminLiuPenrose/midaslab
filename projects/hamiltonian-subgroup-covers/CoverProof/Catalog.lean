module
public import CoverProof.Table

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


abbrev Label (n : ℕ) := Σ k : Fin (n+1), Group (Fin k.val)

instance finiteLabel (n : ℕ) : Finite (Label n) := by
  have (k : Fin (n+1)) : Finite (Group (Fin k.val)) :=
    Finite.of_injective (fun g : Group (Fin k.val) => g.mul) fun _ _ h => Group.ext h
  unfold Label
  infer_instance

def model {n : ℕ} (i : Label n) := Fin i.1.val
instance modelGroup {n : ℕ} (i : Label n) : Group (model i) := i.2
instance modelFinite {n : ℕ} (i : Label n) : Finite (model i) := by unfold model; infer_instance

def iso (n : ℕ) : Setoid (Label n) where
  r i j := Nonempty (model i ≃* model j)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨g⟩ => ⟨e.trans g⟩⟩

abbrev Idx (n : ℕ) := Quotient (iso n)
instance idxFintype (n : ℕ) : Fintype (Idx n) := Fintype.ofFinite _

abbrev rep {n : ℕ} (i : Idx n) := model i.out

theorem represents (n : ℕ) (h : Nat.card G ≤ n) : ∃ i : Idx n, Nonempty (G ≃* rep i) := by
  let e := (Finite.equivFin G).symm
  let L : Label n := ⟨⟨Nat.card G,Nat.lt_succ_of_le h⟩,e.group⟩
  let i : Idx n := Quotient.mk (iso n) L
  have h' : Nonempty (model i.out ≃* model L) := Quotient.exact i.out_eq
  obtain ⟨g⟩ := h'
  have f : model L ≃* G := e.mulEquiv
  exact ⟨i,⟨(g.trans f).symm⟩⟩

theorem rep_size {n : ℕ} (i : Idx n) : Nat.card (rep i) ≤ n := by
  change Nat.card (Fin i.out.1.val) ≤ n
  rw [Nat.card_fin]
  exact Nat.le_of_lt_succ i.out.1.isLt

theorem catalogue (hn : ∀ H : Subgroup G, H.Normal) (n : ℕ) : Table (@rep n) G n := by
  intro N hN
  obtain ⟨i,⟨e⟩⟩ := represents (G := G ⧸ N) n hN
  let p := QuotientGroup.mk' N
  have hp := QuotientGroup.mk'_surjective N
  refine ⟨i,⟨e.toMonoidHom.comp p,e.surjective.comp hp,?_⟩,?_⟩
  · rw [MonoidHom.ker_comp_of_injective _ _ e.injective]
    exact QuotientGroup.ker_mk' _
  · rintro j ⟨f,hf,hker⟩
    let a := QuotientGroup.quotientKerEquivOfSurjective f hf
    let c := QuotientGroup.quotientMulEquivOfEq hker
    have h : Nonempty (model j.out ≃* model i.out) := ⟨(a.symm.trans c).trans e⟩
    exact j.out_eq.symm.trans ((Quotient.sound (s := iso n) h).trans i.out_eq)

end
end SubCovers
