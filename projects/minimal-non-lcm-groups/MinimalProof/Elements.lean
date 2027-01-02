module
public import MinimalProof.Height

@[expose] public section
noncomputable section
namespace LCMBound
open scoped Classical
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {x y : G} {A B : Subgroup G}
variable {k : ℕ}

theorem low_bad (hg : IsPGroup p G) (h : Pattern p G k) (ha : IsCoatom A)
    (hl : Line A (p^k)) (hx : x ∉ A) (ho : orderOf x = p^k) : ¬ Good x := by
  intro hgood
  have na := norm hg ha
  obtain ⟨z,hz⟩ := h.high
  have ht : zpowers x ⊔ A = ⊤ :=
    ha.2 _ (lt_of_le_not_ge le_sup_right (fun e => hx (e (mem_sup_left (mem_zpowers _)))))
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_right.mp (show z ∈ zpowers x ⊔ A by rw [ht]; trivial)
  obtain ⟨m,rfl⟩ := power_nat hu
  have hd : orderOf (x^m * v) ∣ p^k :=
    (hgood m v).trans (Nat.lcm_dvd ((orderOf_pow_dvd _).trans ho.dvd) (line_bound h hl dvd_rfl _ hv))
  rw [hz,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at hd
  omega

theorem good_core (hg : IsPGroup p G) (h : Pattern p G k) (hx : x ∈ frattini G)
    (y : G) : orderOf (x*y) ∣ (orderOf x).lcm (orderOf y) := by
  obtain ⟨M,hm,hy⟩ := in_some_max hg h y
  exact orderOf_dvd_iff_pow_eq_one.mpr (in_maximal h hm (frattini_le_coatom hm hx) hy
    (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _))
    (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)))

theorem good_iff (hg : IsPGroup p G) (h : Pattern p G k) (z : G) :
    Good z ↔ z ∈ frattini G ∨ orderOf z = p^(k+1) := by
  constructor
  · intro hz
    by_cases hc : z ∈ frattini G
    · exact .inl hc
    right
    rcases outer_orders hg h hc with hl|hh
    · obtain ⟨U,V,hu,hv,hne,eu,ev⟩ := h.two
      rw [core_eq hg h.rank_two hu hv hne,mem_inf] at hc
      by_cases hzu : z ∈ U
      · exact (low_bad hg h hv ev (fun e => hc ⟨hzu,e⟩) hl hz).elim
      · exact (low_bad hg h hu eu hzu hl hz).elim
    · exact hh
  · rintro (hc|he) m y
    · exact good_core hg h ((frattini G).pow_mem hc m) _
    · by_cases hd : p ∣ m
      · obtain ⟨l,rfl⟩ := hd
        rw [pow_mul]
        exact good_core hg h ((frattini G).pow_mem (in_core hg z) _) _
      · have e : orderOf (z^m) = p^(k+1) := by
          rw [orderOf_pow,he,((hp.out.coprime_iff_not_dvd.mpr hd).pow_left (k+1)).gcd_eq_one,
            Nat.div_one]
        rw [e]
        exact (exponent_upper hg h _).trans (Nat.dvd_lcm_left _ _)

end LCMBound
end
