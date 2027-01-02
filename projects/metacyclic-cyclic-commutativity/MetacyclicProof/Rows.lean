module
public import MetacyclicProof.Uniform

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] [Finite Q] (f : G →* Q)

abbrev Div (Q : Type*) [Group Q] [Finite Q] := ↥(Nat.card Q).divisors

def hub (c : Q) (d : Div Q) := c ^ (Nat.card Q / d.val)

abbrev Row (c : Q) := Σ d : Div Q, {x : G // f x = hub c d}

def coeff {c : Q} (z : Row f c) := (z.1.val.totient : ℚ) * weight z.2.val

theorem hub_order {c : Q} (hc : orderOf c = Nat.card Q) (d : Div Q) :
    orderOf (hub c d) = d.val := by
  have hd := (Nat.mem_divisors.mp d.property).1
  have hp := Nat.pos_of_dvd_of_pos hd Nat.card_pos
  have he := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) hp
  unfold hub
  rw [orderOf_pow_of_dvd he.ne' (by rw [hc]; exact Nat.div_dvd_of_dvd hd),hc]
  apply Nat.eq_of_mul_eq_mul_right he
  rw [Nat.div_mul_cancel (Nat.div_dvd_of_dvd hd),Nat.mul_div_cancel' hd]

def ordDiv (q : Q) : Div Q := ⟨orderOf q,Nat.mem_divisors.mpr ⟨divides q,Nat.card_pos.ne'⟩⟩

variable [IsCyclic Q] [Fintype Q] [Fintype G]

theorem ordSum (c : Q) (hc : orderOf c = Nat.card Q) (u : Cyc G → ℚ) (d : Div Q) :
    (∑ q : {q : Q // ordDiv q = d}, partSum f u q.val) =
      (d.val.totient : ℚ) * partSum f u (hub c d) := by
  have eq (q : Q) : ordDiv q = d ↔ orderOf q = d.val :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

  have card : Fintype.card {q : Q // ordDiv q = d} = d.val.totient := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight eq),Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient (by
      rw [← Nat.card_eq_fintype_card];exact (Nat.mem_divisors.mp d.property).1)
  calc
    _ = ∑ _ : {q : Q // ordDiv q = d}, partSum f u (hub c d) :=
      Finset.sum_congr rfl fun q _ => uniform f u
        (((eq _).mp q.property).trans (hub_order hc d).symm)
    _ = _ := by rw [sum_const,card_univ,card,nsmul_eq_mul]

theorem reduced (c : Q) (hc : orderOf c = Nat.card Q) (u : Cyc G → ℚ) :
    (∑ z : Row f c, coeff f z * u (generated G z.2.val)) =
    ∑ x : G, weight x * u (generated G x) := by
  rw [Fintype.sum_sigma,← Fintype.sum_fiberwise f]
  change _ = ∑ q : Q, partSum f u q
  rw [← Fintype.sum_fiberwise (ordDiv (Q:=Q))]
  apply Finset.sum_congr rfl
  intro d _
  rw [ordSum f c hc,partSum,mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _

end
end MetaCsd
