module

public import CsdProof.Counts
public import CsdProof.Tally
public import CsdProof.Growth
public import CsdProof.Limit
public import CsdProof.Permute

@[expose] public section

/-!
# Equal subgroup commutativity degrees below one

Problem 5.4 of Tărnăuceanu and Lazorec (2018), also Problem 5.3
of Lazorec's preprint on ZM-groups. Both numerators count ordered pairs.
The trivial subgroup belongs to both sample spaces.
-/

namespace Csd

open scoped Pointwise

/-- The cyclic subgroups of G, including the trivial subgroup. -/
abbrev CyclicSubs (G : Type) [Group G] := {H : Subgroup G // IsCyclic H}

/-- Ordered pairs of subgroups whose product sets agree in either order. -/
abbrev Pairs (G : Type) [Group G] :=
  {r : Subgroup G × Subgroup G //
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)}

/-- Ordered pairs of cyclic subgroups whose product sets agree in either order. -/
abbrev CyclicPairs (G : Type) [Group G] :=
  {r : Subgroup G × Subgroup G // IsCyclic r.1 ∧ IsCyclic r.2 ∧
    (r.1 : Set G) * (r.2 : Set G) = (r.2 : Set G) * (r.1 : Set G)}

/-- For finite G, the probability that two independent uniform subgroups permute. -/
noncomputable def sd (G : Type) [Group G] : ℚ :=
  (Nat.card (Pairs G) : ℚ) / (Nat.card (Subgroup G) : ℚ)^2

/-- For finite G, the probability that two independent uniform cyclic subgroups permute. -/
noncomputable def csd (G : Type) [Group G] : ℚ :=
  (Nat.card (CyclicPairs G) : ℚ) / (Nat.card (CyclicSubs G) : ℚ)^2

namespace Family

variable {p n : ℕ} [Fact p.Prime]

theorem size (p n : ℕ) : Nat.card (W p n) = p * (2^(n+2) * (4*2)) := by
  let e : W p n ≃ ZMod p × V n :=
    { toFun := fun v => (v.x,v.a)
      invFun := fun t => ⟨t.1,t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, card_V]

theorem statistics (hp : 2 < p) (n : ℕ) :
    Nat.card (Subgroup (W p n)) = 27*(p+2*n+3) ∧
    Nat.card (CyclicSubs (W p n)) = 8*(p+2*n+3) ∧
    Nat.card (Pairs (W p n)) + p*(p-1)*27^2 = (27*(p+2*n+3))^2 ∧
    Nat.card (CyclicPairs (W p n)) + p*(p-1)*8^2 = (8*(p+2*n+3))^2 := by
  obtain ⟨h,k,m,l⟩ := tally p n (counts n)
  let e : Param p n ≃ Subgroup (W p n) := classify hp
  have c : {x : Param p n // ok x} ≃ CyclicSubs (W p n) :=
    e.subtypeEquiv (classify_cyclic hp)
  have a : {r : Param p n × Param p n // compat r.1 r.2} ≃ Pairs (W p n) :=
    (e.prodCongr e).subtypeEquiv (fun r => classify_perm hp r.1 r.2)
  have b : {r : Param p n × Param p n // ok r.1 ∧ ok r.2 ∧ compat r.1 r.2} ≃ CyclicPairs (W p n) :=
    (e.prodCongr e).subtypeEquiv (fun r =>
      and_congr (classify_cyclic hp r.1) (and_congr (classify_cyclic hp r.2) (classify_perm hp r.1 r.2)))
  rw [← Nat.card_congr e,← Nat.card_congr c,← Nat.card_congr a,← Nat.card_congr b]
  exact ⟨h,k,m,l⟩

omit [Fact p.Prime] in
private theorem ratio {a t b : ℕ} (ht : 0 < t) (hb : 0 < b) (hp : 2 < p)
    (h : a + p*(p-1)*b^2 = (b*t)^2) :
    (a : ℚ) / ((↑(b*t : ℕ) : ℚ)^2) = 1 - (p:ℚ)*(p-1)/t^2 := by
  have e : (a:ℚ) + p*((p:ℚ)-1)*b^2 = (b*(t:ℚ))^2 := by
    have s := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at s
    exact s
  rw [Nat.cast_mul, eq_sub_of_add_eq e]
  field_simp

theorem formula (hp : 2 < p) (n : ℕ) :
    csd (W p n) = 1 - (p:ℚ)*(p-1)/(p+2*(n:ℚ)+3)^2 ∧
    sd (W p n) = 1 - (p:ℚ)*(p-1)/(p+2*(n:ℚ)+3)^2 := by
  obtain ⟨a,b,c,d⟩ := statistics hp n
  unfold csd sd
  rw [a,b]
  constructor
  · simpa using ratio (t:=p+2*n+3) (b:=8) (by omega) (by decide) hp d
  · simpa using ratio (t:=p+2*n+3) (b:=27) (by omega) (by decide) hp c

/-- The normal cyclic factor and the complement have coprime orders and fail to commute. -/
theorem non_nilpotent (hp : 2 < p) (n : ℕ) : ¬ Group.IsNilpotent (W p n) := by
  intro h
  let j : Multiplicative (ZMod p) →* W p n :=
    { toFun := fun x => ⟨x.toAdd,1⟩
      map_one' := rfl
      map_mul' := by
        intro x y
        apply W.ext
        · rw [mul_x]
          simp
        · simp }
  let a : V n := Multiplicative.ofAdd (1,0,0)
  have ha : odd a := by
    change (1 : ZMod (2^(n+2))).val % 2 = 1
    have : Fact (1 < 2^(n+2)) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
    rw [ZMod.val_one]
  let x : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  let y : W p n := lift 0 a
  have hx : orderOf (j x) ∣ p := by
    have hh : orderOf x ∣ Nat.card (Multiplicative (ZMod p)) :=
      orderOf_dvd_of_pow_eq_one pow_card_eq_one'
    change orderOf x ∣ Nat.card (ZMod p) at hh
    rw [Nat.card_zmod] at hh
    exact dvd_trans (orderOf_map_dvd j x) hh
  have hy : orderOf y ∣ Nat.card (V n) :=
    dvd_trans (orderOf_map_dvd (lift (p:=p) 0) a) (orderOf_dvd_of_pow_eq_one pow_card_eq_one')
  have hco := ((coprime_V hp n).of_dvd_left hx).of_dvd_right hy
  have hc := Group.IsNilpotent.commute_of_orderOf_coprime hco
  have heq := congrArg W.x hc.symm.eq
  change (if odd a then (0:ZMod p) else 0) + (if odd a then -1 else 1) =
      1 + (if odd (1 : V n) then -(if odd a then 0 else 0) else (if odd a then 0 else 0)) at heq
  simp only [ha, ite_true, ite_self, neg_zero, add_zero, zero_add, ZMod.neg_one_eq_one_iff] at heq
  omega

end Family

abbrev W := Family.W 3 0

theorem witness_size : Nat.card W = 96 := Family.size 3 0

theorem exact_counts :
    Nat.card (Subgroup W) = 162 ∧ Nat.card (CyclicSubs W) = 48 ∧
    Nat.card (Pairs W) = 21870 ∧ Nat.card (CyclicPairs W) = 1920 := by
  obtain ⟨h,k,a,b⟩ := Family.statistics (p := 3) (by decide) 0
  unfold W
  refine ⟨h,k,?_,?_⟩
  · exact Nat.add_right_cancel (show Nat.card (Pairs (Family.W 3 0)) + 4374 = 21870 + 4374 from a)
  · exact Nat.add_right_cancel (show Nat.card (CyclicPairs (Family.W 3 0)) + 384 = 1920 + 384 from b)

theorem degrees : csd W = 5/6 ∧ sd W = 5/6 := by
  obtain ⟨h,k,m,n⟩ := exact_counts
  unfold csd sd
  rw [h,k,m,n]
  norm_num

/-- A positive answer to the original existence question. -/
theorem answer : ∃ (G : Type) (_ : Group G), Finite G ∧ csd G = sd G ∧ sd G ≠ 1 := by
  exact ⟨W, inferInstance, inferInstance, degrees.1.trans degrees.2.symm, by rw [degrees.2]; norm_num⟩

/-- Both probabilities and the order of the witness are specified. -/
theorem at96 : ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = 96 ∧
    csd G = 5/6 ∧ sd G = 5/6 :=
  ⟨W, inferInstance, inferInstance, witness_size, degrees⟩

/-- The two parameters are an odd prime p and n = m - 2, with m as in the paper. -/
theorem family (p n : ℕ) (h : p.Prime) (hp : 2 < p) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ Group.IsNilpotent G ∧
      Nat.card G = p * (2^(n+2) * 8) ∧
      csd G = sd G ∧ sd G = 1 - (p:ℚ)*(p-1)/(p+2*(n:ℚ)+3)^2 := by
  let : Fact p.Prime := ⟨h⟩
  obtain ⟨a,b⟩ := Family.formula hp n
  exact ⟨Family.W p n,inferInstance,inferInstance,Family.non_nilpotent hp n,
    Family.size p n,a.trans b.symm,b⟩

/-- Exact equality is dense even on non-nilpotent groups, including approximation to both endpoints. -/
theorem dense_common (x ε : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (he : 0 < ε) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ Group.IsNilpotent G ∧
      csd G = sd G ∧ sd G < 1 ∧
      |(sd G : ℝ) - x| < ε := by
  obtain ⟨p,n,h,hp,ha⟩ := Family.approximate x ε h0 h1 he
  obtain ⟨G,inst,hf,hn,_,eq,f⟩ := family p n h hp
  refine ⟨G,inst,hf,hn,eq,?_,?_⟩
  · rw [f]
    have hpos : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    exact sub_lt_self _ (by positivity)
  · rw [f]
    push_cast
    exact ha

end Csd
