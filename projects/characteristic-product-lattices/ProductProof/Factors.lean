module

public import ProductProof.Fixed

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


def Direct (A : Subgroup G) : Prop :=
  A.Normal ∧ ∃ B : Subgroup G, B.Normal ∧ IsCompl A B

def DisjointFactors (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ (A : Subgroup H) (B : Subgroup K), Direct A → Direct B →
    (A ≃* B) → ∀ a ∈ A, a = (1 : H)

def Silent (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ f : H →* K, (∀ a b, Commute (f a) b) → ∀ a, f a = 1

def flip (e : H × K ≃* H × K) : K × H ≃* K × H :=
  MulEquiv.prodComm.trans (e.trans MulEquiv.prodComm)

def across (e : H × K ≃* H × K) : Subgroup H :=
  ((MonoidHom.fst H K).comp (e.toMonoidHom.comp (MonoidHom.inl H K))).ker

lemma across_iff (e : H × K ≃* H × K) (a : H) :
    a ∈ across e ↔ (e (a,1)).1 = 1 := Iff.rfl

lemma project (s : Silent H K) (e : H × K ≃* H × K) (a : H) :
    ∃ b : H, e (b,1) = (1,(e (a,1)).2) := by
  let r := e.toMonoidHom.comp (MonoidHom.inl H K)
  let f := (MonoidHom.snd H K).comp
    (e.symm.toMonoidHom.comp ((MonoidHom.inr H K).comp ((MonoidHom.snd H K).comp r)))
  have cen (x : H) (y : K) : Commute (f x) y := by
    have h : Commute (e (x,1)) (e (1,y)) := by
      apply Commute.map (f := e)
      show (x,(1 : K)) * (1,y) = (1,y) * (x,1)
      simp
    have q := congrArg Prod.snd h.eq
    have c : Commute ((1 : H),(e (x,1)).2) (e (1,y)) :=
      Prod.ext (show 1 * (e (1,y)).1 = (e (1,y)).1 * 1 by simp) q
    have v := c.map e.symm
    rw [e.symm_apply_apply] at v
    exact v.map (MonoidHom.snd H K)
  have z : (e.symm (1,(e (a,1)).2)).2 = 1 := s f cen a
  refine ⟨(e.symm (1,(e (a,1)).2)).1,?_⟩
  have w := e.apply_symm_apply (1,(e (a,1)).2)
  have j : e.symm (1,(e (a,1)).2) = ((e.symm (1,(e (a,1)).2)).1,1) := Prod.ext rfl z
  exact (congrArg e j).symm.trans w

lemma direct_across (s : Silent H K) (e : H × K ≃* H × K) : Direct (across e) := by
  let F := (MonoidHom.snd H K).comp (e.toMonoidHom.comp (MonoidHom.inl H K))
  refine ⟨MonoidHom.normal_ker _,F.ker,F.normal_ker,?_,?_⟩
  · apply disjoint_def.mpr
    intro x h k
    have q : e (x,1) = 1 := Prod.ext ((across_iff e x).mp h) (show (e (x,1)).2 = 1 from k)
    rw [← map_one e] at q
    exact (Prod.mk.inj (e.injective q)).1
  · apply codisjoint_iff_le_sup.mpr
    intro x _
    obtain ⟨b,hb⟩ := project s e x
    have m : b ∈ across e := (across_iff e b).mpr (congrArg Prod.fst hb)
    have n : b⁻¹*x ∈ F.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv]
      have he := congrArg Prod.snd hb
      exact inv_mul_eq_one.mpr he
    simpa using (across e ⊔ F.ker).mul_mem (mem_sup_left m) (mem_sup_right n)

lemma swap_across (e : H × K ≃* H × K) :
    Nonempty (across e ≃* across (flip e.symm)) := by
  let F := (MonoidHom.snd H K).comp (e.toMonoidHom.comp (MonoidHom.inl H K))
  have h (x : across e) : e (x.val,1) = (1,F x.val) :=
    Prod.ext ((across_iff _ _).mp x.property) rfl
  have h' (y : across (flip e.symm)) :
      e.symm (1,y.val) = ((e.symm (1,y.val)).1,1) :=
    Prod.ext rfl ((across_iff _ _).mp y.property)
  let g := (F.comp (across e).subtype).codRestrict (across (flip e.symm)) (by
    intro x
    change (e.symm (1,F x.val)).2 = 1
    rw [← h x,e.symm_apply_apply])
  apply Nonempty.intro
  apply MulEquiv.ofBijective g
  constructor
  · intro x y he
    have q : F x.val = F y.val := congrArg Subtype.val he
    have l : e (x.val,1) = e (y.val,1) := by rw [h,h,q]
    exact Subtype.ext (Prod.mk.inj (e.injective l)).1
  · intro y
    let a := (e.symm (1,y.val)).1
    have l : e (a,1) = (1,y.val) := by
      change e ((e.symm (1,y.val)).1,1) = _
      rw [← h' y,e.apply_symm_apply]
    have m : a ∈ across e := congrArg Prod.fst l
    exact ⟨⟨a,m⟩,Subtype.ext (show F a = y.val from congrArg Prod.snd l)⟩

end CharProd
