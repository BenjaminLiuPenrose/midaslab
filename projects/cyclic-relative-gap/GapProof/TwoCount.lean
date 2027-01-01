module

public import GapProof.TwoOrder

@[expose] public section

namespace Gap.Two

open Subgroup Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] [Fintype G] {A U M H : Subgroup G}

noncomputable def elts (H : Subgroup G) := univ.filter (fun x : G => x ∈ H)

@[simp] theorem mem_elts {x : G} : x ∈ elts H ↔ x ∈ H := by simp [elts]

theorem generator_count (a : A ≤ H) (ca : IsCyclic A) :
    ((elts H).filter (fun g => zpowers g = A)).card = (Nat.card A).totient := by
  let t := univ.filter (fun x : A => orderOf x = Fintype.card A)
  have ct : t.card = (Nat.card A).totient := by
    rw [Nat.card_eq_fintype_card]
    exact IsCyclic.card_orderOf_eq_totient dvd_rfl
  rw [← ct]
  symm
  refine card_bij (fun (x : A) _ => (x:G)) ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_elts.mpr (a x.property),?_⟩
    apply eq_of_le_of_card_ge (zpowers_le.mpr x.property)
    rw [Nat.card_zpowers]
    have e : orderOf x = Fintype.card A := (mem_filter.mp hx).2
    rw [← Nat.card_eq_fintype_card] at e
    rw [← e,Subgroup.orderOf_mk]
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro x hx
    have e := (mem_filter.mp hx).2
    have ha : x ∈ A := e ▸ mem_zpowers x
    refine ⟨⟨x,ha⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [Subgroup.orderOf_mk,← Nat.card_eq_fintype_card,← e,Nat.card_zpowers]

theorem sum_contribution [Fintype (Subgroup G)] (H : Subgroup G) :
    ∑ g ∈ elts H, contribution g = ((cyc H).card : ℚ) := by
  have ht : ∀ g ∈ elts H, zpowers g ∈ cyc H := fun x hx =>
    mem_cyc.mpr ⟨zpowers_le.mpr (mem_elts.mp hx),isCyclic_zpowers x⟩
  rw [← sum_fiberwise_of_maps_to ht contribution]
  calc
    _ = ∑ _ ∈ cyc H, (1:ℚ) := by
      refine sum_congr rfl fun C hc => ?_
      obtain ⟨a,cc⟩ := mem_cyc.mp hc
      have pos : 0 < (Nat.card C).totient := Nat.totient_pos.mpr Nat.card_pos
      rw [sum_congr rfl (g:=fun _ => 1/((Nat.card C).totient:ℚ)) (fun x hx => by
        have e := (mem_filter.mp hx).2
        rw [contribution,← Nat.card_zpowers x,e])]
      rw [sum_const,nsmul_eq_mul,generator_count a cc]
      have nz : ((Nat.card C).totient:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
      field_simp
    _ = _ := by simp

/-- A coset without involutions contributes strictly less than the subgroup. -/
theorem cyclic_gap [Fintype (Subgroup G)] (h : IsPGroup 2 U) (hg : AllGood U)
    (hm : Half H M) (le : U ≤ H) (lt : ¬ U ≤ M)
    (no : ∀ a ∈ U, a ∉ M → a^2 ≠ 1) :
    ((cyc U).card : ℚ) < 2 * (cyc (U ⊓ M)).card := by
  let N := U ⊓ M
  let S := elts U \ elts N
  have mem (x : G) : x ∈ S ↔ x ∈ U ∧ x ∉ M := by
    simp only [S,N,mem_sdiff,mem_elts,Subgroup.mem_inf]
    tauto
  have sn : S.Nonempty := by
    obtain ⟨x,hx,nx⟩ := IsConcreteLE.not_le_iff_exists.mp lt
    exact ⟨x,(mem _).mpr ⟨hx,nx⟩⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image S orderOf sn
  obtain ⟨uu,um⟩ := (mem _).mp hu
  have toS (v : G) (hv : v ∈ elts N) : u*v ∈ S := by
    obtain ⟨vu,vm⟩ := mem_elts.mp hv
    exact (mem _).mpr ⟨U.mul_mem uu vu, fun h' => um ((M.mul_mem_cancel_right vm).mp h')⟩
  have reindex : ∑ x ∈ S, contribution x = ∑ v ∈ elts N, contribution (u*v) := by
    symm
    refine sum_bij (fun v _ => u*v) toS (fun _ _ _ _ he => mul_left_cancel he) ?_ (fun _ _ => rfl)
    intro x hx
    obtain ⟨xu,xm⟩ := (mem _).mp hx
    refine ⟨u⁻¹*x,mem_elts.mpr ⟨U.mul_mem (U.inv_mem uu) xu,?_⟩,mul_inv_cancel_left _ _⟩
    change u⁻¹*x ∈ M
    rw [hm.mul (H.inv_mem (le uu)) (le xu),inv_mem_iff]
    exact iff_of_false um xm
  have strict : ∑ x ∈ S, contribution x < ∑ v ∈ elts N, contribution v := by
    rw [reindex]
    apply sum_lt_sum
    · exact fun v hv => contribution_le h hg uu (mem_elts.mp hv).1 (hmin _ (toS v hv))
    · refine ⟨1,mem_elts.mpr N.one_mem,?_⟩
      rw [mul_one]
      exact contribution_lt (no u uu um)
  have sub : elts N ⊆ elts U := fun _ hv => mem_elts.mpr (mem_elts.mp hv).1
  rw [← sum_contribution,← sum_contribution,← sum_sdiff (f:=contribution) sub,two_mul]
  exact add_lt_add_left strict _

end Gap.Two
