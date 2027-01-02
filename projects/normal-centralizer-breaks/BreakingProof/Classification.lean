module
public import BreakingProof.Paths

@[expose] public section
namespace NormalBreak
open Subgroup Relation

variable {G : Type*} [Group G] {A : Subgroup G} {x y : G}

def Breaking (A : Subgroup G) : Prop :=
  (∃ H : Subgroup G, H.Normal ∧ A = centralizer (H : Set G)) ∧
  center G < A ∧ A < ⊤ ∧
  ∀ H : Subgroup G, H.Normal → A ≤ centralizer (H : Set G) ∨ centralizer (H : Set G) ≤ A

theorem breaking_iff : Breaking A ↔ Cut A ∧ center G < A ∧ A < ⊤ := by
  constructor
  · rintro ⟨ha,hl,hu,h⟩
    refine ⟨⟨member_iff.mpr ha,?_⟩,hl,hu⟩
    intro B hb
    obtain ⟨K,hK,rfl⟩ := member_iff.mp hb
    exact h K hK
  · rintro ⟨ha,hl,hu⟩
    exact ⟨member_iff.mp ha.1,hl,hu,fun H hn => ha.2 _ (member_iff.mpr ⟨H,hn,rfl⟩)⟩

theorem Member.polar_eq (ha : Member A) : polar (A : Set G) = centralizer (A : Set G) := by
  obtain ⟨H,hH,rfl⟩ := member_iff.mp ha
  unfold polar
  rw [normalClosure_eq_self]

theorem Member.ab (ha : Member A) : A ≤ polar (A : Set G) ↔ IsMulCommutative A := by
  rw [ha.polar_eq, le_centralizer_iff_isMulCommutative]

theorem aut_row (e : G ≃* G) : e y ∈ row (e x) ↔ y ∈ row x := by
  rw [row_iff, row_iff]
  constructor
  · intro h g
    apply e.injective
    simpa only [map_mul, map_inv] using h (e g)
  · intro h g
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e (h (e.symm g))

theorem aut_path (e : G ≃* G) (h : y ∈ basin x) : e y ∈ basin (e x) := by
  have hstep : Step ≤ Function.onFun Step e := by
    intro a b h₁ h₂
    exact h₁ fun z hz => (aut_row e).mp (h₂ ((aut_row e).mpr hz))
  exact ReflTransGen.lift e hstep _ _ h

theorem characteristic (G : Type*) [Group G] : (heart G).Characteristic := by
  refine characteristic_iff_le_comap.mpr fun e x hx => ?_
  change e x ∈ heart G
  refine heart_iff.mpr fun y hy => ?_
  have h : e.symm y ∈ basin x := by simpa using aut_path e.symm hy
  simpa using (aut_row e).mpr (heart_iff.mp hx _ h)

theorem largest (G : Type*) [Group G] :
    Cut (heart G) ∧ IsMulCommutative (heart G) ∧
    ∀ A : Subgroup G, Cut A → IsMulCommutative A → A ≤ heart G :=
  ⟨heart_cut G, (heart_cut G).1.ab.mp (heart_self G),
    fun _ ha hc _ hx => good_mem (ha.good (ha.1.ab.mpr hc) hx)⟩

theorem dual_big (ha : Cut A) (hu : A < ⊤) : center G < polar (A : Set G) := by
  refine lt_of_le_not_ge (center_le_centralizer _) fun h => hu.not_ge ?_
  rw [← ha.1.closed, ha.dual.1.polar_eq]
  exact le_trans (centralizer_center.ge) (centralizer_le h)

theorem has_good (h : Breaking A) : ∃ x : G, x ∉ center G ∧ Good x := by
  obtain ⟨ha,hl,hu⟩ := breaking_iff.mp h
  rcases ha.2 _ ⟨(A : Set G),rfl⟩ with hle|hle
  · obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (show ¬(A : Set G) ⊆ center G from hl.not_ge)
    exact ⟨x,hn,ha.good hle hx⟩
  · obtain ⟨x,hx,hn⟩ := Set.not_subset.mp
      (show ¬(polar (A : Set G) : Set G) ⊆ center G from (dual_big ha hu).not_ge)
    exact ⟨x,hn,ha.dual.good (hle.trans ha.1.closed.ge) hx⟩

theorem heart_breaks (hn : x ∉ center G) (hx : Good x) : Breaking (heart G) := by
  have h := good_mem hx
  refine breaking_iff.mpr ⟨heart_cut G, lt_of_le_not_ge (center_le_centralizer _)
    (fun he => hn (he h)), lt_of_le_not_ge le_top fun he => hn ?_⟩
  have hh := heart_self G h
  rw [(heart_cut G).1.polar_eq] at hh
  exact mem_center_iff.mpr fun y => mem_centralizer_iff.mp hh y (he (mem_top _))

theorem classification (G : Type*) [Group G] :
    (∃ A : Subgroup G, Breaking A) ↔ ∃ x : G, x ∉ center G ∧ Good x :=
  ⟨fun ⟨_,h⟩ => has_good h, fun ⟨_,hn,hx⟩ => ⟨_,heart_breaks hn hx⟩⟩

end NormalBreak
