module
public import MinimalProof.Levels

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}
def Minimal (G : Type) [Group G] : Prop :=
  ¬ LCM G ∧ ∀ M : Subgroup G, M ≠ ⊤ → LCM M

def Line (M : Subgroup G) (d : ℕ) : Prop :=
  ∀ z ∈ M, z ∉ frattini G → orderOf z = d

structure Pattern (p : ℕ) (G : Type) [Group G] (k : ℕ) : Prop where
  rank_two : (frattini G).index = p^2
  inside : LCM (frattini G)
  bound : ∀ z ∈ frattini G, z^(p^k) = 1
  layers : ∀ M : Subgroup G, IsCoatom M → Line M (p^k) ∨ Line M (p^(k+1))
  two : ∃ A B : Subgroup G, IsCoatom A ∧ IsCoatom B ∧ A ≠ B ∧ Line A (p^k) ∧ Line B (p^k)
  high : ∃ z : G, orderOf z = p^(k+1)

omit [Finite G] in
theorem next_order (_hg : IsPGroup p G) {z : G} {k : ℕ}
    (he : z^(p^(k+1)) = 1) (hd : z^(p^k) ≠ 1) : orderOf z = p^(k+1) := by
  obtain ⟨m,hm,e⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_iff_pow_eq_one.mpr he)
  rcases Nat.eq_or_lt_of_le hm with h|h
  · rwa [h] at e
  · exact (hd (orderOf_dvd_iff_pow_eq_one.mp (e.dvd.trans (Nat.pow_dvd_pow p (by omega))))).elim

theorem forward (hg : IsPGroup p G) (h : Minimal G) : ∃ k, Pattern p G k := by
  have := hg.isNilpotent
  obtain ⟨k,x,y,hx,hy,bad⟩ := witness hg h.1
  have gen : Pair x y := fun M hm hn =>
    Classical.byContradiction fun ne => bad (product_in M (h.2 _ ne) hm hn hx hy)
  have xne : zpowers x ≠ ⊤ := fun e =>
    bad (power_of_member hx (by rw [e]; trivial))
  have yne : zpowers y ≠ ⊤ := fun e =>
    bad (power_of_member hy (by rw [e]; trivial))
  obtain ⟨A,ha,hax⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left xne
  obtain ⟨B,hb,hby⟩ := (eq_top_or_exists_le_coatom (zpowers y)).resolve_left yne
  have u := zpowers_le.mp hax
  have v := zpowers_le.mp hby
  have ea := all_in_max hx hy gen A ha u (h.2 A ha.1)
  have eb := all_in_max hy hx gen.flip B hb v (h.2 B hb.1)
  have common := core_pair hg gen ha hb u v
  have mate (z : G) (hz : z ∉ frattini G) :
      ∃ w : G, Pair z w ∧ w^(p^k) = 1 := by
    rw [common,mem_inf] at hz
    by_cases hm : z ∈ A
    · exact ⟨y,(swap hg gen.flip hb v (fun e => hz ⟨hm,e⟩)).flip,hy⟩
    · exact ⟨x,(swap hg gen ha u hm).flip,hx⟩
  have allpow (z : G) : z^(p^(k+1)) = 1 := by
    rw [pow_succ,pow_mul']
    exact ea _ (max_pow hg ha z)
  have low (M : Subgroup G) (hm : IsCoatom M) (hl : ∀ z ∈ M, z^(p^k) = 1) :
      Line M (p^k) := by
    intro z hz hc
    obtain ⟨w,hw,hw'⟩ := mate z hc
    exact Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (hl z hz))
      (line_floor hg hw hm hz (h.2 _ hm.1) hw' ⟨x*y,bad⟩)
  have hf : frattini G ≠ ⊤ := fun ht =>
    ha.1 (top_unique (ht ▸ frattini_le_coatom ha))
  refine ⟨k,core_index hg gen ha hb u v,h.2 _ hf,
    (fun z hz => ea _ (frattini_le_coatom ha hz)),?_,
    ⟨A,B,ha,hb,fun e => avoid gen ha u (e.symm ▸ v),low _ ha ea,low _ hb eb⟩,
    ⟨_,next_order hg (allpow _) bad⟩⟩
  intro M hm
  by_cases he : ∀ z ∈ M, z^(p^k) = 1
  · exact .inl (low M hm he)
  right
  intro z hz hc
  apply next_order hg (allpow _)
  intro he'
  obtain ⟨w,hw,hw'⟩ := mate z hc
  exact he (all_in_max he' hw' hw M hm hz (h.2 _ hm.1))

end LCMBound
end
