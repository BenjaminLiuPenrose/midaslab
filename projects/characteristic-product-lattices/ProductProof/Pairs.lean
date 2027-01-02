module

public import ProductProof.Shear

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


def Pair {P : Type*} [PartialOrder P] (X Y : P) : Prop :=
  (∀ U : P, U ≤ X → U ≤ Y → ∀ V : P, U ≤ V) ∧
  (∀ U : P, X ≤ U → Y ≤ U → ∀ V : P, V ≤ U)

lemma pair_iso {P R : Type*} [PartialOrder P] [PartialOrder R]
    (e : P ≃o R) {X Y : P} (h : Pair X Y) : Pair (e X) (e Y) := by
  constructor
  · intro U a b V
    apply e.symm.le_iff_le.mp
    exact h.1 _ (by simpa using e.symm.monotone a)
      (by simpa using e.symm.monotone b) _
  · intro U a b V
    apply e.symm.le_iff_le.mp
    exact h.2 _ (by simpa using e.symm.monotone a)
      (by simpa using e.symm.monotone b) _

def full (G : Type*) [Group G] : Ch G := ⟨⊤,by
  exact characteristic_iff_map_le.mpr fun _ => le_top⟩
def zeroCh (G : Type*) [Group G] : Ch G := ⟨⊥,by
  exact characteristic_iff_le_comap.mpr fun _ => bot_le⟩

lemma pair_compl {X Y : Ch G} (h : Pair X Y) : IsCompl X.val Y.val := by
  have infc : (X.val ⊓ Y.val).Characteristic := by
    apply characteristic_iff_le_comap.mpr
    intro u a ha
    exact ⟨stable X u ha.1,stable Y u ha.2⟩
  have supc : (X.val ⊔ Y.val).Characteristic := by
    apply characteristic_iff_map_le.mpr
    intro u
    rw [Subgroup.map_sup,characteristic_iff_map_eq.mp X.property,
      characteristic_iff_map_eq.mp Y.property]
  exact ⟨disjoint_iff_inf_le.mpr
    (h.1 ⟨_,infc⟩ (show X.val ⊓ Y.val ≤ X.val from inf_le_left)
      (show X.val ⊓ Y.val ≤ Y.val from inf_le_right) (zeroCh G)),
    codisjoint_iff_le_sup.mpr (h.2 ⟨_,supc⟩ (show X.val ≤ X.val ⊔ Y.val from le_sup_left)
      (show Y.val ≤ X.val ⊔ Y.val from le_sup_right) (full G))⟩

def parts (X : Ch (H × K)) : Ch H × Ch K :=
  (⟨X.val.comap (MonoidHom.inl H K),characteristic_iff_le_comap.mpr fun u _ ha =>
    stable X (u.prodCongr (MulEquiv.refl K)) ha⟩,
   ⟨X.val.comap (MonoidHom.inr H K),characteristic_iff_le_comap.mpr fun u _ ha =>
    stable X ((MulEquiv.refl H).prodCongr u) ha⟩)

def box (A : Ch H × Ch K) : Subgroup (H × K) := A.1.val.prod A.2.val

lemma box_mono {A B : Ch H × Ch K} : box A ≤ box B ↔ A ≤ B := by
  constructor
  · intro e
    exact ⟨fun x hx => (mem_prod.mp (e (show (x,1) ∈ box A from
      ⟨hx,one_mem _⟩))).1,fun y hy => (mem_prod.mp (e (show (1,y) ∈ box A from
      ⟨one_mem _,hy⟩))).2⟩
  · exact fun e _ h => ⟨e.1 h.1,e.2 h.2⟩

lemma box_le (X : Ch (H × K)) : box (parts X) ≤ X.val := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  simpa using X.val.mul_mem (show (a,1) ∈ X.val from ha) (show (1,b) ∈ X.val from hb)

lemma split (X Y : Ch (H × K)) (h : IsCompl X.val Y.val) :
    X.val = box (parts X) := by
  apply le_antisymm _ (box_le X)
  intro a ha
  have hx := preserved X Y h ((MonoidHom.inl H K).comp (MonoidHom.fst H K))
    (by
      intro u v hc
      have f := congrArg Prod.fst hc.eq
      have s := congrArg Prod.snd hc.eq
      exact Prod.ext f
        (show 1 * v.2 = v.2 * 1 by simp)) a ha
  have hy := preserved X Y h ((MonoidHom.inr H K).comp (MonoidHom.snd H K))
    (by
      intro u v hc
      have f := congrArg Prod.fst hc.eq
      have s := congrArg Prod.snd hc.eq
      exact Prod.ext (show 1 * v.1 = v.1 * 1 by simp)
        s) a ha
  exact ⟨hx,hy⟩

lemma pair_parts (X Y : Ch (H × K)) (h : IsCompl X.val Y.val) :
    Pair (parts X) (parts Y) := by
  constructor
  · intro U a b V
    rw [← box_mono] at a b ⊢
    exact (h.disjoint.le_bot.trans bot_le).trans' (le_inf
      (a.trans (box_le X)) (b.trans (box_le Y)))
  · intro U a b V
    rw [← box_mono] at a b ⊢
    rw [← split X Y h] at a
    rw [← split Y X h.symm] at b
    exact le_top.trans (h.codisjoint.top_le.trans (sup_le a b))

lemma axes : Pair (full H,zeroCh K) (zeroCh H,full K) := by
  constructor
  · rintro ⟨U,V⟩ hu hv ⟨W,Z⟩
    exact ⟨(show U.val ≤ ⊥ from hv.1).trans bot_le,(show V.val ≤ ⊥ from hu.2).trans bot_le⟩
  · rintro ⟨U,V⟩ hu hv ⟨W,Z⟩
    exact ⟨(show W.val ≤ ⊤ from le_top).trans (show ⊤ ≤ U.val from hu.1),
      (show Z.val ≤ ⊤ from le_top).trans (show ⊤ ≤ V.val from hv.2)⟩

end CharProd
