module
public import MetacyclicProof.Lifts

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] (f : G →* Q) [IsCyclic f.ker]
variable {x y z : G}

variable {X Y : G}

theorem kill {a : G} {b : ℕ} (ha : a ∈ zpowers x) (hb : orderOf x ∣ b) :
    a^b = 1 := by
  obtain ⟨i,rfl⟩ := natPower ha
  rw [← pow_mul,mul_comm,pow_mul,orderOf_dvd_iff_pow_eq_one.mp hb,one_pow]

theorem trace_of_pair [Finite Q] (h : Match f x y X Y) (hz : z ∈ f.ker) (ht : z ∈ pair x y) :
    z ^ scale f x y ∈ traceSet f X Y (scale f x y) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := ht
  dsimp only at hz ⊢
  rw [MonoidHom.mem_ker,map_mul] at hz
  have h1 : f a ∈ zpowers (f X) := by
    rw [← h.full,← MonoidHom.map_zpowers,← MonoidHom.map_zpowers]
    refine ⟨⟨a,ha,rfl⟩,⟨b⁻¹,inv_mem hb,?_⟩⟩
    rw [map_inv,eq_inv_of_mul_eq_one_left hz]
  have hp := orderOf_pos (f X)
  obtain ⟨i,hi,eq⟩ := finitePower h1 hp
  refine Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩
  let u := a / X^i
  let v := Y^i*b
  have hu : u ∈ f.ker := by rw [MonoidHom.mem_ker];simp [u,eq]
  have hv : v ∈ f.ker := by rw [MonoidHom.mem_ker];simp [v,← h.agree,eq,hz]
  have hd := diff_ker f h.agree i
  have u1 := foot_in f ((zpowers x).div_mem ha ((zpowers x).pow_mem h.left i)) hu
  have v1 := foot_in f ((zpowers y).mul_mem ((zpowers y).pow_mem h.right i) hb) hv

  have e : a*b = u * diff X Y i * v := by unfold u v diff; simp only [div_eq_mul_inv]; group
  have hu' : u ^ scale f x y = 1 := kill u1 (Nat.dvd_lcm_left _ _)
  have hv' : v ^ scale f x y = 1 := kill v1 (Nat.dvd_lcm_right _ _)
  rw [e,(ker_comm f (f.ker.mul_mem hu hd) hv).mul_pow,
    (ker_comm f hu hd).mul_pow,hu',hv',one_mul,mul_one]

theorem pair_of_trace (h : Match f x y X Y) (hz : z ∈ f.ker)
    (ht : z ^ scale f x y ∈ traceSet f X Y (scale f x y)) : z ∈ pair x y := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
  have hd := diff_ker f h.agree i
  have he : (z / diff X Y i)^scale f x y = 1 := by
    rw [div_eq_mul_inv, (ker_comm f hz hd).inv_right.mul_pow, inv_pow,hi,mul_inv_cancel]
  obtain ⟨u,hu,v,hv,eq⟩ := split f (foot_mem f x) (foot_mem f y)
    (f.ker.div_mem hz hd) he
  obtain ⟨a,ha,b,hb,hab⟩ := diff_pair f h i
  dsimp only at eq hab
  have ec := (ker_comm f ((foot_mem f y |> zpowers_le.mpr) hv) hd).eq
  refine ⟨u*a,mul_mem (foot_le f x hu) ha,b*v,mul_mem hb (foot_le f y hv),?_⟩
  dsimp only
  rw [mul_assoc u,← mul_assoc a,hab,← ec,← mul_assoc,eq]
  exact div_mul_cancel _ _

end
end MetaCsd
