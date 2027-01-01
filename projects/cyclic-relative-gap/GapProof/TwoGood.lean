module

public import GapProof.TwoHalves

@[expose] public section

namespace Gap.Two

open Subgroup Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] {A B H M L : Subgroup G}

theorem split_product (h : Perm A B) (a : A ≤ M) (m : M ≤ A ⊔ B) :
    M = A ⊔ (B ⊓ M) := by
  refine le_antisymm ?_ (sup_le a inf_le_right)
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := perm_decompose h (m hz)
  exact mul_mem_sup hx ⟨hy, (M.mul_mem_cancel_left (a hx)).mp hz⟩

theorem incomparable_halves [Finite G] (h : IsPGroup 2 (A ⊔ B : Subgroup G))
    (ha : ¬ A ≤ B) (hb : ¬ B ≤ A) :
    ∃ M L, Half (A ⊔ B) M ∧ Half (A ⊔ B) L ∧ A ≤ M ∧ B ≤ L ∧
       ¬ B ≤ M ∧ ¬ A ≤ L ∧ M < A ⊔ B ∧ L < A ⊔ B := by
  obtain ⟨M,hm,a,m⟩ := half_exists h (lt_of_le_not_ge le_sup_left (fun t => hb (le_sup_right.trans t)))
  obtain ⟨L,hl,b,l⟩ := half_exists h (lt_of_le_not_ge le_sup_right (fun t => ha (le_sup_left.trans t)))
  exact ⟨M,L,hm,hl,a,b,fun k => m.not_ge (sup_le a k),fun k => l.not_ge (sup_le k b),m,l⟩

variable [Fintype (Subgroup G)] {w : Subgroup G → ℚ}

theorem hereditary (hw : Rules w) (h : IsPGroup 2 A)
    (ca : IsCyclic A) (ga : Good A) : AllGood A := by
  intro X hx _
  rcases lt_or_eq_of_le hx with lt | rfl
  · exact hw.proper h ca lt
  · exact ga

variable [Finite G]

theorem good_sup (hw : Rules w) (h : IsPGroup 2 H) (ab : A ⊔ B = H)
    (ca : IsCyclic A) (cb : IsCyclic B) (ga : Good A) (gb : Good B) : AllGood H := by
  induction H using WellFoundedLT.induction generalizing A B with
  | ind H ih =>
    subst H
    by_cases ha : A ≤ B
    · rw [sup_eq_right.mpr ha] at h ⊢
      exact hereditary hw h cb gb
    by_cases hb : B ≤ A
    · rw [sup_eq_left.mpr hb] at h ⊢
      exact hereditary hw h ca ga
    obtain ⟨M,L,hm,hl,a,b,bm,al,m,l⟩ := incomparable_halves h ha hb
    have gm : AllGood M := by
      have cc : IsCyclic (B ⊓ M : Subgroup G) := isCyclic_of_le inf_le_left
      exact ih M m (h.to_le m.le) (split_product (ga B cb) a m.le).symm ca cc ga
        (hereditary hw (h.to_le le_sup_right) cb gb _ inf_le_left cc)
    have gl : AllGood L := by
      have cc : IsCyclic (A ⊓ L : Subgroup G) := isCyclic_of_le inf_le_left
      have e := split_product (gb A ca) b (show L ≤ B ⊔ A by rw [sup_comm]; exact l.le)
      exact ih L l (h.to_le l.le) e.symm cb cc gb
        (hereditary hw (h.to_le le_sup_left) ca ga _ inf_le_left cc)
    have gn : AllGood (M ⊓ L) := fun X hx => gm X (hx.trans inf_le_left)
    have sm : ((cyc (M ⊓ L)).card : ℚ) < (cyc M).card := by
      exact_mod_cast cyc_lt (lt_of_le_not_ge inf_le_left (fun t => al ((a.trans t).trans inf_le_right)))
    have sl : ((cyc (M ⊓ L)).card : ℚ) < (cyc L).card := by
      exact_mod_cast cyc_lt (lt_of_le_not_ge inf_le_right (fun t => bm ((b.trans t).trans inf_le_left)))
    by_contra hh
    have de := dissection w hm hl
    rw [Dgood w hw gm,Dgood w hw gl,Dgood w hw gn,hw.total _ hh] at de
    linarith [Dnonneg w hw (third hm hl)]

def kernel (hw : Rules w) (h : IsPGroup 2 H) : Subgroup G where
  carrier := {x | x ∈ H ∧ Good (zpowers x)}
  one_mem' := by
    refine ⟨H.one_mem,?_⟩
    rw [zpowers_one_eq_bot]
    exact fun Y _ => (set_mul_normal_comm _ _).symm
  inv_mem' := fun {x} hx => ⟨H.inv_mem hx.1, by rw [zpowers_inv]; exact hx.2⟩
  mul_mem' := by
    intro x y hx hy
    have le : zpowers x ⊔ zpowers y ≤ H := sup_le (zpowers_le.mpr hx.1) (zpowers_le.mpr hy.1)
    have gg := good_sup hw (h.to_le le) rfl (isCyclic_zpowers x) (isCyclic_zpowers y) hx.2 hy.2
    exact ⟨H.mul_mem hx.1 hy.1, gg _ (zpowers_le.mpr
      (mul_mem_sup (mem_zpowers x) (mem_zpowers y))) (isCyclic_zpowers _)⟩

theorem kernel_le (hw : Rules w) (h : IsPGroup 2 H) : kernel hw h ≤ H := fun _ hx => hx.1

theorem kernel_good (hw : Rules w) (h : IsPGroup 2 H) : AllGood (kernel hw h) := by
  intro C hc cc
  obtain ⟨x,rfl⟩ := C.isCyclic_iff_exists_zpowers_eq.mp cc
  exact (hc (mem_zpowers x)).2

theorem kernel_half (hw : Rules w) (h : IsPGroup 2 H) (b : ¬ AllGood H) :
    Half H (kernel hw h) := by
  have lt : kernel hw h < H := lt_of_le_not_ge (kernel_le hw h) (fun t =>
    b (fun C hc => kernel_good hw h C (hc.trans t)))
  obtain ⟨M,hm,le,m⟩ := half_exists h lt
  suffices kernel hw h = M by rwa [this]
  by_contra ne
  have bm : ¬ AllGood M := by
    intro gm
    exact ne (le_antisymm le (fun x hx => ⟨hm.le hx,
      gm _ (zpowers_le.mpr hx) (isCyclic_zpowers x)⟩))
  have le' : cyc M ⊂ cyc H := by
    refine ⟨fun C hc => mem_cyc.mpr ⟨(mem_cyc.mp hc).1.trans m.le,(mem_cyc.mp hc).2⟩,?_⟩
    exact fun h' => (cyc_lt m).not_ge (card_le_card h')
  have neg : ∑ C ∈ cyc H \ cyc M, (1 - w C) < 0 := by
    refine sum_neg (fun C hc => ?_) (sdiff_nonempty.mpr le'.2)
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hc
    obtain ⟨ch,cc⟩ := mem_cyc.mp hin
    have bc : ¬ Good C := by
      intro gc
      apply hout
      refine mem_cyc.mpr ⟨?_,cc⟩
      obtain ⟨x,rfl⟩ := C.isCyclic_iff_exists_zpowers_eq.mp cc
      exact zpowers_le.mpr (le ⟨ch (mem_zpowers x),gc⟩)
    have bot : (⊥ : Subgroup G) < C := bot_lt_iff_ne_bot.mpr (by
      rintro rfl
      exact bc (fun Y _ => (set_mul_normal_comm _ _).symm))
    rw [hw.maximal (h.to_le ch) cc bc,sub_neg]
    have one : 1 ≤ (cyc (⊥ : Subgroup G)).card :=
      Finset.card_pos.mpr ⟨⊥,mem_cyc.mpr ⟨le_rfl,by infer_instance⟩⟩
    exact_mod_cast one.trans_lt (cyc_lt bot)
  have s := sum_sdiff (f:=fun C => 1 - w C) le'.1
  change _ + D w M = D w H at s
  rw [hw.total _ b,hw.total _ bm,add_zero] at s
  exact neg.ne s

end Gap.Two
