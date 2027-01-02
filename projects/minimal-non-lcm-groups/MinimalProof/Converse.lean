module
public import MinimalProof.Forward

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}
variable {k : ℕ}

omit [Finite G] hp in
theorem line_bound (h : Pattern p G k) {M : Subgroup G} {d : ℕ}
    (hl : Line M d) (hd : p^k ∣ d) : ∀ z ∈ M, orderOf z ∣ d := by
  intro z hz
  by_cases hzf : z ∈ frattini G
  · exact (orderOf_dvd_iff_pow_eq_one.mpr (h.bound _ hzf)).trans hd
  · exact (hl z hz hzf).dvd

omit [Finite G] hp in
theorem in_maximal (h : Pattern p G k) (hm : IsCoatom A) {u v : G} {d : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (ux : u^d = 1) (vx : v^d = 1) : (u*v)^d = 1 := by
  by_cases hi : u ∈ frattini G ∧ v ∈ frattini G
  · exact product_in _ h.inside hi.1 hi.2 ux vx
  obtain ⟨r,hline,hd⟩ : ∃ r, Line A r ∧ p^k ∣ r := by
    rcases h.layers _ hm with h'|h'
    · exact ⟨_,h',dvd_rfl⟩
    · exact ⟨_,h',Nat.pow_dvd_pow _ (by omega)⟩
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (line_bound h hline hd _ (A.mul_mem hu hv)).trans
  by_cases hx : u ∈ frattini G
  · exact (hline _ hv (fun hy => hi ⟨hx,hy⟩)).symm.dvd.trans (orderOf_dvd_iff_pow_eq_one.mpr vx)
  · exact (hline _ hu hx).symm.dvd.trans (orderOf_dvd_iff_pow_eq_one.mpr ux)

omit hp in
theorem proper (h : Pattern p G k) (M : Subgroup G) (hm : M ≠ ⊤) : LCM M := by
  obtain ⟨A,ha,hle⟩ := (eq_top_or_exists_le_coatom M).resolve_left hm
  intro u n v
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply Subtype.ext
  let d := (orderOf (u^n)).lcm (orderOf v)
  have h1 : ((u^n : M) : G)^d = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((Subgroup.orderOf_coe _).dvd.trans (Nat.dvd_lcm_left _ _))
  have h2 : (v : G)^d = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((Subgroup.orderOf_coe _).dvd.trans (Nat.dvd_lcm_right _ _))
  simpa only [Subgroup.coe_pow,Subgroup.coe_mul,Subgroup.coe_one] using
    in_maximal h ha (hle (u^n).property) (hle v.property) h1 h2

theorem converse (hg : IsPGroup p G) (h : Pattern p G k) : Minimal G := by
  refine ⟨?_,proper h⟩
  intro all
  obtain ⟨U,V,hu,hv,hne,eu,ev⟩ := h.two
  have nv := norm hg hv
  have ht : U ⊔ V = ⊤ := hu.2 _ (lt_of_le_not_ge le_sup_left
    (fun e => hne (eq_of_idx (le_sup_right.trans e) (by rw [idx hg hu,idx hg hv])).symm))
  obtain ⟨z,hz⟩ := h.high
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp
    (show z ∈ U ⊔ V by rw [ht]; trivial)
  have e := root_product all
    (orderOf_dvd_iff_pow_eq_one.mp (line_bound h eu dvd_rfl _ ha))
    (orderOf_dvd_iff_pow_eq_one.mp (line_bound h ev dvd_rfl _ hb))
  have e' := Nat.le_of_dvd (pow_pos hp.out.pos k) (orderOf_dvd_iff_pow_eq_one.mpr e)
  rw [hz] at e'
  exact (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self k)).not_ge e'

end LCMBound
end
