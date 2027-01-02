module
public import MinimalProof.Converse

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}
variable {k : ℕ}

theorem in_some_max (hg : IsPGroup p G) (h : Pattern p G k) (z : G) :
    ∃ M : Subgroup G, IsCoatom M ∧ z ∈ M := by
  obtain ⟨a,b,d,hx,hy,bad⟩ := fail (converse hg h).1
  rcases eq_top_or_exists_le_coatom (zpowers z) with e|⟨M,hm,le⟩
  · obtain ⟨i,rfl⟩ := power_nat (show a ∈ zpowers z by rw [e]; trivial)
    obtain ⟨j,rfl⟩ := power_nat (show b ∈ zpowers z by rw [e]; trivial)
    exact (bad (by rw [(Commute.pow_pow_self z i j).mul_pow,hx,hy,mul_one])).elim
  · exact ⟨_,hm,zpowers_le.mp le⟩

theorem in_core (hg : IsPGroup p G) (z : G) : z^p ∈ frattini G := by
  rw [frattini,Order.radical]
  simp only [Subgroup.mem_iInf]
  exact fun _ hm => max_pow hg hm z

theorem core_height (hg : IsPGroup p G) (h : Pattern p G k) :
    (∀ z ∈ frattini G, z^(p^k) = 1) ∧ ∃ z ∈ frattini G, orderOf z = p^k := by
  obtain ⟨z,he⟩ := h.high
  refine ⟨h.bound,z^p,in_core hg z,?_⟩
  rw [orderOf_pow,he,pow_succ,Nat.gcd_eq_right (dvd_mul_left _ _)]
  exact Nat.div_eq_of_eq_mul_left hp.out.pos rfl

theorem outer_orders (hg : IsPGroup p G) (h : Pattern p G k) {z : G} (hz : z ∉ frattini G) :
    orderOf z = p^k ∨ orderOf z = p^(k+1) := by
  obtain ⟨M,hm,hz'⟩ := in_some_max hg h z
  exact (h.layers M hm).imp (fun e => e z hz' hz) (fun e => e z hz' hz)

theorem exponent_upper (hg : IsPGroup p G) (h : Pattern p G k) (z : G) :
    orderOf z ∣ p^(k+1) := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [pow_succ,pow_mul']
  exact h.bound _ (in_core hg z)

theorem height_pos (hg : IsPGroup p G) (h : Pattern p G k) : 0 < k := by
  obtain ⟨U,V,hu,hv,hne,eu,ev⟩ := h.two
  have hle : ¬ U ≤ V := fun hh => hne (eq_of_idx hh (by rw [idx hg hv,idx hg hu]))
  by_contra! he
  apply hle
  intro z hz
  by_cases hc : z ∈ frattini G
  · exact frattini_le_coatom hv hc
  · have e := eu z hz hc
    rw [show k = 0 by omega,pow_zero,orderOf_eq_one_iff] at e
    rw [e]; exact V.one_mem

end LCMBound
end
