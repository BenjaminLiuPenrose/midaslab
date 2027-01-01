module

public import ACProof.Lift
public import ACProof.Control
public import ACProof.Kernel

@[expose] public section
namespace AC
open SemidirectProduct

variable {N B A : Type} [CommGroup N] [Finite N] [IsCyclic N]
  [CommGroup B] [Finite B] [CommGroup A] [Finite A]
  (f : B →* A) (α : A →* MulAut N)
  (hi : Function.Injective α) (hc : (Nat.card N).Coprime (Nat.card B))
  (ho : Odd (Nat.card N)) (hs : Squarefree (Nat.card N))
  (hf : ∀ b : B, f b = 1 ↔ b ^ Nat.card A = 1)

local instance finiteAmbient : Finite (N ⋊[α.comp f] B) :=
  Finite.of_equiv (N × B) SemidirectProduct.equivProd.symm

omit [IsCyclic N] [Finite A] in
include hc ho hs in
private theorem kernel (K : Subgroup (N ⋊[α.comp f] B)) (z : L K)
    (h : z.val.val.right = 1) : z = 1 := by
  have hd : Nat.card K ∣ Nat.card N * Nat.card B := by
    rw [← SemidirectProduct.card (φ := α.comp f)]
    exact K.card_subgroup_dvd_card
  apply Subtype.ext
  apply fixed_trivial hc ho hs hd z.val (mem_L.mp z.property)
  rw [← Subgroup.orderOf_coe]
  have h' : z.val.val = inl z.val.val.left := by
    rw [← inl_left_mul_inr_right z.val.val]
    simp [h]
  rw [h']
  exact (orderOf_map_dvd _ _).trans (orderOf_dvd_natCard _)

include hi hc ho hs hf in
/-- Arbitrary subgroups give embeddings. Full preimages with compatible parity
give every element of the desired image. -/
theorem compareSubgroup (K : Subgroup (N ⋊[α.comp f] B)) (C : Subgroup B)
    (π : K →* C) (hπ : ∀ x, (π x).val = x.val.right) (honto : Function.Surjective π) :
    (∃ U : Subgroup A, Nonempty (U ≃* L K)) ∧
    ((Odd (Nat.card C) ∨ 2 ∣ Nat.card (C.map f)) →
      (∀ a : N, inl a ∈ K) → Nonempty (C.map f ≃* L K)) := by
  let ψ := f.comp C.subtype
  have hψ (c : C) : ψ c = 1 ↔ c ^ Nat.card A = 1 := by
    change f c.val = 1 ↔ _
    rw [hf]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hin : Function.Injective (π.comp (L K).subtype) := by
    intro x y h
    change π x.val = π y.val at h
    apply div_eq_one.mp
    apply kernel f α hc ho hs K
    rw [← hπ, Subgroup.coe_div, map_div, h, div_self']
    rfl
  have hl (c : C) (h : ψ c = 1) :
      ∃ z : K, π z = c ∧ z ∈ Subgroup.center K ∧ orderOf z = orderOf c := by
    obtain ⟨x,hx⟩ := honto c
    obtain ⟨z,hz,hzc,hzo⟩ :=
      liftcentral f α K hc c.val h ⟨x, by rw [← hπ,hx]⟩
    exact ⟨z, Subtype.ext ((hπ z).trans hz), hzc, hzo.trans (Subgroup.orderOf_coe c)⟩
  obtain ⟨⟨j,hj⟩,full⟩ := control π ψ _ rfl hψ hin hl
  refine ⟨⟨j.range, ⟨(MonoidHom.ofInjective hj).symm⟩⟩, ?_⟩
  have hr : ψ.range = C.map f := by
    ext a
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨c.val,c.property,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b,hb⟩,rfl⟩
  rw [← hr]
  intro par allN
  apply full par
  intro c
  obtain ⟨x,rfl⟩ := honto c
  obtain ⟨z,hz⟩ := fixedlift f α K hi hc allN (Nat.card A) hf (fun _ => pow_card_eq_one') x
  exact ⟨z,Subtype.ext (by rw [hπ, Subgroup.coe_pow, hπ, hz])⟩
end AC
