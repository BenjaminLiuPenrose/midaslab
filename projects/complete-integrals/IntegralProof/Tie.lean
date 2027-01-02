module
public import IntegralProof.Four
open Subgroup
namespace IntegralTest
variable {G : Type*} [Group G] [Finite G]

private theorem normal_three {x : G} (h : Nat.card G = 12) (hx : orderOf x = 3)
    (hn : (zpowers x).Normal) : ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  let f := MulAut.conjNormal (H := zpowers x)
  have d := f.range.card_subgroup_dvd_card
  rw [IsCyclic.card_mulAut, Nat.card_zpowers,hx] at d
  change Nat.card f.range ∣ 2 at d
  have k := f.ker.index_mul_card
  rw [index_ker,h] at k
  have even : 2 ∣ Nat.card f.ker := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ d with hd|hd <;>
      rw [hd] at k <;> omega
  let := Fintype.ofFinite f.ker
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card (G := f.ker) 2
    (by rwa [← Nat.card_eq_fintype_card])
  have hc : Commute (y : G) x := by
    have e := MonoidHom.mem_ker.mp y.property
    have i := MulAut.conjNormal_apply (H := zpowers x) (y : G) ⟨x,mem_zpowers x⟩
    change ↑(f y.val ⟨x,mem_zpowers x⟩) = y.val * x * y.val⁻¹ at i
    rw [e] at i
    exact (mul_inv_eq_iff_eq_mul.mp i.symm)
  have hy' : orderOf (y : G) = 2 := by
    obtain ⟨z,hz⟩ := y
    rw [Subgroup.orderOf_mk] at hy
    exact hy
  have o : orderOf (y.val * x) = 6 := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hy',hx]; decide),hy',hx]
  refine ⟨zpowers (y.val * x), isCyclic_zpowers _, ?_⟩
  have t := (zpowers (y.val * x)).card_mul_index
  rw [Nat.card_zpowers,o,h] at t
  omega

private theorem faithful_four (h : Nat.card G = 12) (P : Subgroup G)
    (hp : Nat.card P = 3) (hn : ¬ P.Normal) : Nonempty (G ≃* Alt4) := by
  have core : P.normalCore = ⊥ := by
    have d := card_dvd_of_le P.normalCore_le
    rw [hp] at d
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ d with e|e
    · exact (eq_bot_iff_card _).mpr e
    · have i := eq_of_le_of_card_ge P.normalCore_le (by rw [hp,e])
      exact (hn (i ▸ P.normalCore_normal)).elim
  have c : Nat.card (G ⧸ P) = 4 := by
    have i := P.card_mul_index
    rw [hp,h,index_eq_card] at i
    omega
  let e := (Finite.equivFinOfCardEq c).permCongrHom
  let f := MulAction.toPermHom G (G ⧸ P)
  let g : G →* Sym4 := e.toMonoidHom.comp f
  have inj : Function.Injective g := by
    have fi : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff]
      exact P.normalCore_eq_ker.symm.trans core
    exact e.injective.comp fi
  have u : G ≃* g.range := MonoidHom.ofInjective inj
  have eq : g.range = Alt4 := by
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    have m := g.range.card_mul_index
    have s : Nat.card Sym4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
    rw [← Nat.card_congr u.toEquiv,h,s] at m
    omega
  rw [← eq]
  exact ⟨u⟩

public theorem twelve (h : Nat.card G = 12) :
    Nonempty (G ≃* Alt4) ∨ ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  let := Fintype.ofFinite G
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) 3 (by
    rw [← Nat.card_eq_fintype_card,h]; decide)
  by_cases hn : (zpowers x).Normal
  · exact Or.inr (normal_three h hx hn)
  · exact Or.inl (faithful_four h _ (by rw [Nat.card_zpowers,hx]) hn)

end IntegralTest
