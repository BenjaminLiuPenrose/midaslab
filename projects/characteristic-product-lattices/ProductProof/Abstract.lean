module

public import ProductProof.Pairs

@[expose] public section
open Subgroup
namespace CharProd

variable {G H K : Type*} [Group G] [Group H] [Group K]


variable [Finite H] [Finite K]

lemma axes_char (e : Ch (H × K) ≃o Ch H × Ch K) :
    (box (full H,zeroCh K)).Characteristic ∧ (box (zeroCh H,full K)).Characteristic := by
  let A := Ch H × Ch K
  let D := {t : A × A // Pair t.1 t.2}
  have good (t : D) := pair_compl (pair_iso e.symm t.property)
  let F : D → D := fun t =>
    ⟨(parts (e.symm t.val.1),parts (e.symm t.val.2)),pair_parts _ _ (good t)⟩
  have inj : Function.Injective F := by
    intro t u h
    have v := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext
    · apply e.symm.injective
      apply Subtype.ext
      rw [split _ _ (good t),split _ _ (good u)]
      exact congrArg box (congrArg Prod.fst v)
    · apply e.symm.injective
      apply Subtype.ext
      rw [split _ _ (good t).symm,split _ _ (good u).symm]
      exact congrArg box (congrArg Prod.snd v)
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj ⟨(_, _),axes⟩
  have eq := congrArg Subtype.val ht
  have l := split _ _ (good t)
  have r := split _ _ (good t).symm
  have a : parts (e.symm t.val.1) = (full H,zeroCh K) := congrArg Prod.fst eq
  have b : parts (e.symm t.val.2) = (zeroCh H,full K) := congrArg Prod.snd eq
  rw [a] at l
  rw [b] at r
  rw [← l, ← r]
  exact ⟨Subtype.property _,Subtype.property _⟩

def Diagonal (H K : Type*) [Group H] [Group K] : Prop :=
  ∀ e : H × K ≃* H × K, ∃ u : H ≃* H, ∃ v : K ≃* K, ∀ a b, e (a,b) = (u a,v b)

lemma diagonal (c : (box (full H,zeroCh K)).Characteristic ∧
    (box (zeroCh H,full K)).Characteristic) : Diagonal H K := by
  intro e
  let f := (MonoidHom.fst H K).comp (e.toMonoidHom.comp (MonoidHom.inl H K))
  let g := (MonoidHom.snd H K).comp (e.toMonoidHom.comp (MonoidHom.inr H K))
  have f1 (a : H) : e (a,1) = (f a,1) := by
    have h := characteristic_iff_le_comap.mp c.1 e
      (show (a,1) ∈ box (full H, zeroCh K) from ⟨mem_top _, one_mem _⟩)
    exact Prod.ext rfl (mem_bot.mp h.2)
  have g1 (b : K) : e (1,b) = (1,g b) := by
    have h := characteristic_iff_le_comap.mp c.2 e
      (show (1,b) ∈ box (zeroCh H, full K) from ⟨one_mem _, mem_top _⟩)
    exact Prod.ext (mem_bot.mp h.1) rfl
  have fi : Function.Injective f := by
    intro a b h
    have q : e (a,1) = e (b,1) := by rw [f1,f1,h]
    exact (Prod.mk.inj (e.injective q)).1
  have gi : Function.Injective g := by
    intro a b h
    have q : e (1,a) = e (1,b) := by rw [g1,g1,h]
    exact (Prod.mk.inj (e.injective q)).2
  refine ⟨MulEquiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,
    MulEquiv.ofBijective g ⟨gi,Finite.surjective_of_injective gi⟩,fun a b => ?_⟩
  change e (a,b) = (f a, g b)
  simpa [f1,g1] using (map_mul e (a,1) (1,b))

lemma pack_char (h : Diagonal H K) (A : Ch H × Ch K) : (box A).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro e
  obtain ⟨u,v,hu⟩ := h e
  rintro ⟨a,b⟩ h
  change e (a,b) ∈ box A
  rw [hu]
  exact ⟨stable _ u h.1,stable _ v h.2⟩

theorem abstract_iff :
    Nonempty (Ch (H × K) ≃o Ch H × Ch K) ↔
    Diagonal H K ∧ ∀ X : Ch (H × K), X.val = box (parts X) := by
  constructor
  · rintro ⟨e⟩
    have d := diagonal (axes_char e)
    refine ⟨d,fun X => ?_⟩
    let f : Ch H × Ch K → Ch (H × K) := fun A => ⟨box A,pack_char d A⟩
    have inj : Function.Injective f := by
      intro a b h
      exact le_antisymm (box_mono.mp (show box a ≤ box b from
        (congrArg Subtype.val h).le)) (box_mono.mp (congrArg Subtype.val h).ge)
    have sur := ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,Nat.card_congr e.symm.toEquiv⟩).2
    obtain ⟨A,rfl⟩ := sur X
    apply le_antisymm _ (box_le _)
    rintro ⟨a,b⟩ h
    exact ⟨⟨h.1,one_mem _⟩,⟨one_mem _,h.2⟩⟩
  · rintro ⟨d,h⟩
    let f : Ch H × Ch K → Ch (H × K) := fun A => ⟨box A,pack_char d A⟩
    have lm (a b) : f a ≤ f b ↔ a ≤ b := box_mono
    have r (X) : f (parts X) = X := Subtype.ext (h X).symm
    have l (a) : parts (f a) = a :=
      le_antisymm ((lm _ _).mp (r _).le) ((lm _ _).mp (r _).ge)
    let o : Ch H × Ch K ≃o Ch (H × K) :=
      { toFun := f, invFun := parts, left_inv := l, right_inv := r,
        map_rel_iff' := lm _ _ }
    exact ⟨o.symm⟩
end CharProd
