module
public import CyclicityProof.Abundance
open ArithmeticFunction
namespace CycReal

private theorem adjust {r s : ℕ} (hr : 0 < r) (lt : r < s) (hn : ¬ 3 ∣ s-r) :
    ∃ b R S : ℕ, 0 < b ∧ 0 < R ∧ R < S ∧ R.Coprime S ∧ 3 ∣ S-R ∧
      s*(2*b+7)*R = r*(2*b+8)*S := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (r*s) (by decide : 1 < (3:ℕ))
  let M := 3^N
  have mp : 0 < M := by unfold M; positivity
  have : NeZero M := ⟨mp.ne'⟩
  have co : (s-r).Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm
  have u : IsUnit ((s:ZMod M)-r) := by
    rw [← Nat.cast_sub lt.le]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (co.pow_right _)
  have v : IsUnit (2:ZMod M) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 M).mpr
      ((by decide : Nat.Coprime 2 3).pow_right _)
  let y := ((2:ZMod M)⁻¹ * (((s:ZMod M)-r)⁻¹ * r - 7))
  let b := y.val + (r+1)*M
  have hb : r < b := by
    have := Nat.le_mul_of_pos_right (r+1) mp
    unfold b
    omega
  have eb : (b : ZMod M) = y := by simp [b]
  let A := r*(2*b+8)
  let B := s*(2*b+7)
  have ap : 0 < A := by unfold A; positivity
  have ab : A < B := by
    unfold A B
    nlinarith
  have eq : A ≡ B [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    unfold A B
    push_cast
    have e : ((s:ZMod M)-r)*(2*b+7) = r := by
      rw [eb]
      unfold y
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ v, one_mul,sub_add_cancel,
        ← mul_assoc, ZMod.mul_inv_of_unit _ u,one_mul]
    linear_combination -e
  let g := Nat.gcd A B
  let R := A/g
  let S := B/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ ap
  have ea : g*R = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have es : g*S = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have lt' : R < S := (Nat.mul_lt_mul_left gp).mp (by rwa [ea,es])
  have ng : ¬ M ∣ g := by
    intro hm
    have fa : M ∣ s*A := dvd_mul_of_dvd_right (hm.trans (Nat.gcd_dvd_left A B)) _
    have fb : M ∣ r*B := dvd_mul_of_dvd_right (hm.trans (Nat.gcd_dvd_right A B)) _
    rw [show s*A = r*B+r*s by unfold A B; ring] at fa
    exact (not_le.mpr hN) (Nat.le_of_dvd (Nat.mul_pos hr (hr.trans lt) : 0 < r*s) ((Nat.dvd_add_right fb).mp fa))
  refine ⟨b,R,S,by omega,Nat.pos_of_mul_pos_left (ea.symm ▸ ap),lt',
    Nat.coprime_div_gcd_div_gcd gp,?_,?_⟩
  · by_contra h
    apply ng
    have d := (Nat.modEq_iff_dvd' ab.le).mp eq
    rw [← es,← ea,← Nat.mul_sub] at d
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left N).dvd_of_dvd_mul_right d
  · change B*R = A*S
    rw [← es,← ea]
    ring

public theorem parameters {r s : ℕ} (hr : 0 < r) (lt : r < s) (co : r.Coprime s) :
    ∃ m a : ℕ, 1 < m ∧ m.Coprime 42 ∧ 0 < a ∧
    let X := a*sigma 0 m+m
    let Y := a*sigma 0 m+sigma 1 m
    s*X = r*Y ∨ ∃ b : ℕ, 0 < b ∧ s*(2*b+7)*X = r*(2*b+8)*Y := by
  by_cases h : 3 ∣ s-r
  · obtain ⟨m,a,hm,cm,ha,eq⟩ := inversion_parameters hr lt co h
    exact ⟨m,a,hm,cm,ha,Or.inl eq⟩
  obtain ⟨b,R,S,hb,hR,hs,cp,d,e⟩ := adjust hr lt h
  obtain ⟨m,a,hm,cm,ha,eq⟩ := inversion_parameters hR hs cp d
  refine ⟨m,a,hm,cm,ha,Or.inr ⟨b,hb,?_⟩⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < S by omega)
  rw [← mul_assoc, mul_comm S, mul_assoc,eq,← mul_assoc,e]
  ring

end CycReal
