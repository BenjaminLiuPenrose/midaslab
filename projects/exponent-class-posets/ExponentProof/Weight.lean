module
public import ExponentProof.Defs
public import ExponentProof.Frames

@[expose] public section
namespace ExpClasses
open Monoid Subgroup

theorem Mixed.weight {a : ℕ} (h : Mixed a) (ha : 0 < a) : 2 ≤ weight a := by
  obtain ⟨p,q,hp,hq,pd,qd,ne⟩ := h
  have x := (Nat.mem_primeFactorsList ha.ne').mpr ⟨hp,pd⟩
  have y := (Nat.mem_primeFactorsList ha.ne').mpr ⟨hq,qd⟩
  unfold ExpClasses.weight
  generalize a.primeFactorsList = l at *
  match l with
  | [] => simp at x
  | [_] => simp at x y; exact (ne (x.trans y.symm)).elim
  | _::_::_ => simp

theorem strict {a b : ℕ} (d : a ∣ b) (h : a < b) : weight a < weight b := by
  obtain ⟨k,rfl⟩ := d
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hk : k ≠ 0 := by rintro rfl; simp at h
  have hk1 : k ≠ 1 := by rintro rfl; simp at h
  have L : 0 < k.primeFactorsList.length :=
    List.length_pos_iff.mpr (mt (Nat.primeFactorsList_eq_nil _).mp (not_or.mpr ⟨hk,hk1⟩))
  unfold weight
  rw [(Nat.perm_primeFactorsList_mul ha hk).length_eq, List.length_append]
  omega

variable {G : Type*} [Group G] [Finite G] {a b c : ℕ}

omit [Finite G] in
theorem Value.up (h : Value G a) : Link G a (exponent G) := by
  obtain ⟨H,rfl⟩ := h
  exact ⟨H,⊤,le_top,rfl,exponent_eq_of_mulEquiv topEquiv⟩

theorem gap (ab : Link G a b) (bc : Link G b c) (n : ¬Link G a c) :
    Mixed a ∧ a < b ∧ b < c ∧ c < exponent G ∧
      weight a < weight b ∧ weight b + 2 ≤ weight (exponent G) := by
  have m : Mixed a := by
    by_contra h
    by_cases ha : a = 1
    · apply n
      rw [ha]
      exact prime_link bc.right Nat.prime_two (k := 0) (by simp)
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ha
    have he : a = p ^ a.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd ab.left.pos.ne'
        fun {q} hq qd => by_contra fun ne => h ⟨q,p,hq,hp,qd,pd,ne⟩
    apply n
    rw [he]
    exact prime_link bc.right hp (he ▸ ab.dvd.trans bc.dvd)
  have x := (Nat.le_of_dvd ab.right.pos ab.dvd).lt_of_ne (fun e => n (e ▸ bc))
  have y := (Nat.le_of_dvd bc.right.pos bc.dvd).lt_of_ne (fun e => n (e ▸ ab))
  have ce := bc.right.up
  have z := (Nat.le_of_dvd ce.right.pos ce.dvd).lt_of_ne (fun e => n (e ▸ ab.left.up))
  have u := strict bc.dvd y
  have v := strict ce.dvd z
  exact ⟨m,x,y,z,strict ab.dvd x,by omega⟩

theorem threshold (h : weight (exponent G) ≤ 4) : Partial G := by
  refine ⟨fun ha => ha.refl,fun ha hb => ha.antisymm hb,?_⟩
  intro a b c ab bc
  by_contra n
  obtain ⟨m,_,_,_,l,r⟩ := gap ab bc n
  have := m.weight ab.left.pos
  omega

end ExpClasses
