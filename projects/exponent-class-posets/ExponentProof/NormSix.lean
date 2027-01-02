module
public import ExponentProof.ModuleSix

@[expose] public section
namespace Sharp
open Equiv Equiv.Perm SemidirectProduct Monoid Subgroup

def cyc (i j k : I) (hi : i ≠ k) (hj : k ≠ j) : A :=
  ⟨swap i k * swap k j,mul_mem_alternatingGroup_of_isSwap ⟨_,_,hi,rfl⟩ ⟨_,_,hj,rfl⟩⟩

theorem triple (v : V) (hn : ∀ g : A, g^3 = 1 → ∀ i t, norm g v i t = 0)
    {i j k t : I} (hi : i ≠ k) (hj : k ≠ j)
    (h : (cyc i j k hi hj)^3 = 1)
    (e : (cyc i j k hi hj).val⁻¹ i = j) (f : (cyc i j k hi hj).val⁻¹ j = k)
    (d : (cyc i j k hi hj).val⁻¹ t = t) :
    atV v i + atV v j + atV v k = 0 := by
  have hh := hn _ h i t
  rw [norm,e,f,d,d] at hh
  unfold diff at hh
  rw [← sub_zero (atV v i + _ + _), ← thrice (atV v t)]
  convert hh using 1
  · abel
  exact thrice _

theorem norm_forces (v : V) (hn : ∀ g : A, g^3 = 1 → ∀ i t, norm g v i t = 0) :
    v = 1 := by
  have h012 := triple v hn (i := 0) (j := 1) (k := 2) (t := 3) (by decide) (by decide)
    (by apply Subtype.ext; apply Perm.ext; intro a; fin_cases a <;> rfl) rfl rfl rfl
  have h013 := triple v hn (i := 0) (j := 1) (k := 3) (t := 2) (by decide) (by decide)
    (by apply Subtype.ext; apply Perm.ext; intro a; fin_cases a <;> rfl) rfl rfl rfl
  have h014 := triple v hn (i := 0) (j := 1) (k := 4) (t := 2) (by decide) (by decide)
    (by apply Subtype.ext; apply Perm.ext; intro a; fin_cases a <;> rfl) rfl rfl rfl
  have h015 := triple v hn (i := 0) (j := 1) (k := 5) (t := 2) (by decide) (by decide)
    (by apply Subtype.ext; apply Perm.ext; intro a; fin_cases a <;> rfl) rfl rfl rfl
  have h023 := triple v hn (i := 0) (j := 2) (k := 3) (t := 1) (by decide) (by decide)
    (by apply Subtype.ext; apply Perm.ext; intro a; fin_cases a <;> rfl) rfl rfl rfl
  rw [at5, add_zero] at h015
  rw [h015,zero_add] at h012 h013 h014
  rw [h012,h013,add_zero,add_zero] at h023
  rw [h023,zero_add] at h015
  apply vext
  intro i
  rw [at1]
  fin_cases i
  · exact h023
  · exact h015
  · exact h012
  · exact h013
  · exact h014
  exact at5 v

theorem cube_lift {H : Subgroup E} (h : exponent H = 60) (x : E) (hx : x ∈ H)
    (d : (proj x)^3 = 1) : x^3 = 1 := by
  have nine : x^9 = 1 := by
    rw [show 9 = 3*3 by decide,pow_mul]
    exact ker3 _ (by rw [map_pow,d])
  have a := order_dvd_exponent (⟨x,hx⟩ : H)
  rw [Subgroup.orderOf_mk,h] at a
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one nine) a)

theorem diff_zero (x : E) (h : x^3 = 1) (i j : I) : norm (proj x) x.left i j = 0 := by
  rw [← cube_norm,h,one_left,diff,at1,at1,sub_self]

theorem kill {H : Subgroup E} (h : exponent H = 60) (sur : H.map proj = ⊤)
    (v : V) (hv : (inl v : E) ∈ H) : v = 1 := by
  apply norm_forces
  intro g hg i j
  obtain ⟨x,hx,rfl⟩ := mem_map.mp (show g ∈ H.map proj by rw [sur]; trivial)
  have u := diff_zero x (cube_lift h x hx hg) i j
  have eq : proj (inl v * x) = proj x := by rw [map_mul]; exact one_mul _
  have w := diff_zero (inl v * x) (cube_lift h _ (H.mul_mem hv hx) (by rw [eq,hg])) i j
  rw [eq,mul_left,left_inl,right_inl,map_one,MulAut.one_apply] at w
  have a : norm (proj x) (v * x.left) i j = norm (proj x) v i j + norm (proj x) x.left i j := by
    simp only [norm,dif_mul]
    abel
  rwa [a,u,add_zero] at w

theorem exp_proj (H : Subgroup E) : exponent H ∣ exponent (H.map proj) * 3 := by
  rw [exponent_dvd_iff_forall_pow_eq_one]
  rintro ⟨x,hx⟩
  apply Subtype.ext
  rw [Subgroup.coe_pow, pow_mul]
  apply ker3
  rw [map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp (by
    have e := order_dvd_exponent (⟨proj x,mem_map_of_mem proj hx⟩ : H.map proj)
    rwa [Subgroup.orderOf_mk] at e)

theorem proj_inj {H : Subgroup E} (h : exponent H = 60) :
    Function.Injective (proj.comp H.subtype) := by
  have sur : H.map proj = ⊤ := by
    apply force
    have d := exp_proj H
    rw [h] at d
    omega
  apply (proj.comp H.subtype).ker_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  rintro ⟨x,hx⟩ he
  have pr : x.right = 1 := he
  have ee : (inl x.left : E) = x := by
    apply SemidirectProduct.ext
    · rfl
    exact pr.symm
  have hv := kill h sur x.left (by rw [ee]; exact hx)
  rw [mem_bot]
  apply Subtype.ext
  exact SemidirectProduct.ext hv pr

theorem missing : ¬ ExpClasses.Link E 15 60 := by
  rintro ⟨K,H,le,hk,hh⟩
  have inj : Function.Injective (proj.comp K.subtype) :=
    (proj_inj hh).comp (inclusion_injective le)
  exact no15 _ ((exponent_eq_of_mulEquiv (MonoidHom.ofInjective inj)).symm.trans hk)

end Sharp
