module
public import BreakingProof.Polar

@[expose] public section
namespace NormalBreak
open Subgroup Relation

variable {G : Type*} [Group G] {A : Subgroup G} {x y : G}

def Step (x y : G) : Prop := ¬ row y ≤ row x
def basin (x : G) : Set G := {y | ReflTransGen Step x y}
def Good (x : G) : Prop := ∀ y ∈ basin x, y ∈ row x

theorem Cut.reachable (h : Cut A) (hx : x ∈ A) : basin x ⊆ A := by
  intro y hy
  change ReflTransGen Step x y at hy
  induction hy with
  | refl => exact hx
  | @tail u v _ hs hu =>
    rcases h.dual.2 (row v) ⟨_,rfl⟩ with hv|hv
    · exact h.1.closed.le (mem_polar.mpr hv)
    · exact (hs (hv.trans (mem_polar.mp (show u ∈ polar (polar (A : Set G) : Set G)
        from extn _ hu)))).elim

theorem basin_cut (x : G) : Cut (polar (basin x)) := by
  refine cut_of_rows ⟨_,rfl⟩ fun y => ?_
  by_cases hy : y ∈ basin x
  · exact .inl (anti (Set.singleton_subset_iff.mpr hy))
  · refine .inr fun z hz => rows.mpr fun u hu => ?_
    by_contra hn
    exact hy (ReflTransGen.tail hu (show Step u y from fun h => hn (h hz)))

theorem Cut.good (h : Cut A) (hc : A ≤ polar (A : Set G)) (hx : x ∈ A) : Good x :=
  fun _ hy => mem_polar.mp (hc hx) (h.reachable hx hy)

theorem good_iff : Good x ↔ ∃ A : Subgroup G, Cut A ∧ A ≤ polar (A : Set G) ∧ x ∈ A := by
  constructor
  · intro h
    let B := polar (basin x)
    have hb : Cut B := basin_cut x
    have h₁ : x ∈ B := mem_polar.mpr (fun y => h y)
    have h₂ : x ∈ polar (B : Set G) := extn _ (show x ∈ basin x from ReflTransGen.refl)
    rcases hb.2 _ ⟨(B : Set G),rfl⟩ with hle|hle
    · exact ⟨B,hb,hle,h₁⟩
    · exact ⟨_,hb.dual,hle.trans (extn _),h₂⟩
  · rintro ⟨A,h,hc,hx⟩
    exact h.good hc hx

def heart (G : Type*) [Group G] : Subgroup G :=
  polar (polar {x : G | Good x} : Set G)

theorem good_mem (hx : Good x) : x ∈ heart G := extn {x : G | Good x} hx

theorem heart_cut (G : Type*) [Group G] : Cut (heart G) := by
  refine cut_of_rows ⟨_,rfl⟩ fun y => ?_
  by_cases hs : ∀ x : G, Good x → x ∈ row y
  · exact .inl (Member.hull (A := row y) ⟨_,rfl⟩ (fun {x} => hs x))
  · push Not at hs
    obtain ⟨x,hx,hxy⟩ := hs
    obtain ⟨A,h,hc,ha⟩ := good_iff.mp hx
    have hle := (h.2 (row y) ⟨_,rfl⟩).resolve_left (fun hl => hxy (hl ha))
    exact .inr fun _ hz => good_mem (h.good hc (hle hz))

theorem heart_self (G : Type*) [Group G] : heart G ≤ polar (heart G : Set G) := by
  let S := {x : G | Good x}
  have h : S ⊆ polar S := by
    intro x hx
    obtain ⟨A,ha,hc,hxa⟩ := good_iff.mp hx
    refine mem_polar.mpr fun y hy => ?_
    obtain ⟨B,hb,hd,hyb⟩ := good_iff.mp hy
    rcases ha.2 B hb.1 with hl|hl
    · exact mem_polar.mp (hd (hl hxa)) hyb
    · exact mem_polar.mp (hc hxa) (hl hyb)
  have hp : heart G ≤ polar S := Member.hull (A := polar S) ⟨_,rfl⟩ h
  exact hp.trans (Member.closed (A := polar S) ⟨_,rfl⟩).ge

theorem heart_iff : x ∈ heart G ↔ Good x :=
  ⟨(heart_cut G).good (heart_self G), good_mem⟩

end NormalBreak
