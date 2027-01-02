module

public import ProductProof.Blocks

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


structure Glue (H K : Type*) [Group H] [Group K] where
  A : Subgroup H
  B : Subgroup K
  M : Subgroup A
  N : Subgroup B
  [left : M.Normal]
  [right : N.Normal]
  iso : A ⧸ M ≃* B ⧸ N

attribute [instance] Glue.left Glue.right

namespace Glue
variable (D : Glue H K)

def related (x : D.A) (y : D.B) : Prop :=
  D.iso (QuotientGroup.mk' D.M x) = QuotientGroup.mk' D.N y

def link : Subgroup (H × K) :=
  (D.iso.toMonoidHom.graph.comap ((QuotientGroup.mk' D.M).prodMap
    (QuotientGroup.mk' D.N))).map (D.A.subtype.prodMap D.B.subtype)

lemma mem_link (t : H × K) :
    t ∈ D.link ↔ ∃ x : D.A, ∃ y : D.B, D.related x y ∧ (x.val,y.val) = t := by
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    exact ⟨x,y,h,e⟩
  · rintro ⟨x,y,h,e⟩
    exact ⟨(x,y),h,e⟩

lemma encode (S : Subgroup (H × K)) : ∃ D : Glue H K, D.link = S := by
  obtain ⟨A,B,M,N,hM,hN,e,h⟩ := goursat (I := S)
  exact ⟨@Glue.mk H K _ _ A B M N hM hN e,h.symm⟩

def Valid : Prop :=
  ∀ (L : Block H K) (x : D.A) (y : D.B), D.related x y →
    ∃ x' : D.A, ∃ y' : D.B, D.related x' y' ∧
      (x'.val,y'.val) = (L.a x.val * L.b y.val,L.c x.val * L.d y.val)

theorem criterion [Finite H] [Finite K] : D.Valid ↔ D.link.Characteristic := by
  rw [characteristic_iff_le_comap]
  constructor
  · intro h e t ht
    obtain ⟨x,y,m,rfl⟩ := (D.mem_link t).mp ht
    obtain ⟨L,l⟩ := Block.represent e
    change e (x.val,y.val) ∈ D.link
    rw [← l,D.mem_link]
    exact h L x y m
  · intro h L x y m
    apply (D.mem_link (L.aut (x.val,y.val))).mp
    exact h L.aut ((D.mem_link _).mpr ⟨x,y,m,rfl⟩)

end Glue

def Catalog (H K : Type*) [Group H] [Group K] :=
  {S : Subgroup (H × K) // ∃ D : Glue H K, D.Valid ∧ S = D.link}

instance : PartialOrder (Catalog H K) := inferInstanceAs
  (PartialOrder {S : Subgroup (H × K) // ∃ D : Glue H K, D.Valid ∧ S = D.link})

def catalogIso [Finite H] [Finite K] : Catalog H K ≃o Ch (H × K) where
  toFun S := ⟨S.val,by
    obtain ⟨D,h,e⟩ := S.property
    rw [e]; exact D.criterion.mp h⟩
  invFun X := ⟨X.val, by
    obtain ⟨D,e⟩ := Glue.encode X.val
    exact ⟨D,D.criterion.mpr (e.symm ▸ X.property),e.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end CharProd
