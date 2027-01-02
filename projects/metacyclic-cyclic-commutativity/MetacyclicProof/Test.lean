module
public import MetacyclicProof.Fibre

@[expose] public section
namespace MetaCsd
open Subgroup Finset
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

variable {Q : Type*} [Group Q] (f : G →* Q) [IsCyclic f.ker]
variable {x y z : G}

variable {X Y : G}

theorem ratio_ker (e : f X = f Y) : X/Y ∈ f.ker := by
  rw [MonoidHom.mem_ker,map_div,e,div_self']

theorem diff_mem (e : f X = f Y) (i : ℕ) : diff X Y i ∈ zpowers (X/Y) := by
  let H := zpowers (X/Y)
  letI := normal f (ratio_ker f e)
  induction i with
  | zero => simp [diff]
  | succ i ih =>
    have h := H.mul_mem (Subgroup.Normal.conj_mem _ ih X) (mem_zpowers (X/Y))
    convert h using 1
    unfold diff
    rw [pow_succ' X,pow_succ' Y]
    simp only [div_eq_mul_inv]
    group

theorem trace_sub (e : f X = f Y) (b : ℕ) :
    (traceSet f X Y b : Set G) ⊆ zpowers ((X/Y)^b) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k,hk⟩ := natPower (diff_mem f e i)
  rw [← hk,← pow_mul,mul_comm,pow_mul]
  exact (zpowers ((X/Y)^b)).pow_mem (mem_zpowers _) _

def passes (x y X Y : G) : Prop :=
  let b := scale f x y
  let m := orderOf ((X/Y)^b)
  (cross x y ^ b)^m = 1 ∧ (traceSet f X Y b).card = m

theorem card_eq {s : Finset G} (hs : (s : Set G) ⊆ zpowers x) :
    s.card = orderOf x ↔ (s : Set G) = zpowers x := by
  let _ := Fintype.ofFinite G
  let T := (zpowers x : Set G).toFinset
  have he : (T : Set G) = zpowers x := Set.coe_toFinset _
  have hc : T.card = orderOf x := by
    calc
      _ = Nat.card ↥(T : Set G) := by simp
      _ = Nat.card (zpowers x) := by rw [he];rfl
      _ = _ := Nat.card_zpowers x
  rw [← hc,← he,Finset.coe_inj]
  constructor
  · exact fun e => Finset.eq_of_subset_of_card_le
      (show s ⊆ T from Finset.coe_subset.mp (he.symm ▸ hs)) e.ge
  · exact fun e => congrArg _ e

theorem criterion [Finite Q] [IsCyclic Q] (h : Match f x y X Y) :
    Perm (zpowers x) (zpowers y) ↔ passes f x y X Y := by
  let b := scale f x y
  let w := (X/Y)^b
  let t := traceSet f X Y b
  have hw := f.ker.pow_mem (ratio_ker f h.agree) b
  have hc : cross x y ∈ f.ker := by
    let _ := IsCyclic.commGroup (α:=Q)
    rw [MonoidHom.mem_ker,cross,map_div,map_mul,map_mul,mul_comm,div_self']
  change _ ↔ (cross x y ^ b)^orderOf w = 1 ∧ t.card = orderOf w
  rw [card_eq (trace_sub f h.agree b)]
  constructor
  · intro hp
    obtain ⟨H,he,hx,hy⟩ := pair_subgroup hp
    have h1 : cross x y ^ b ∈ t := trace_of_pair f h hc (by
      rw [← he]; exact H.div_mem (H.mul_mem hx hy) (H.mul_mem hy hx))
    refine ⟨kill (trace_sub f h.agree b h1) (dvd_refl _),Set.Subset.antisymm
      (trace_sub f h.agree b) ?_⟩
    intro z hz
    obtain ⟨i,rfl⟩ := natPower hz
    rw [← pow_mul,mul_comm b,pow_mul]
    apply trace_of_pair f h (f.ker.pow_mem (ratio_ker f h.agree) i)
    rw [← he]
    exact H.pow_mem (H.div_mem (zpowers_le.mpr hx h.left) (zpowers_le.mpr hy h.right)) _
  · rintro ⟨hc',he⟩
    letI := normal f hc
    apply swap_of_cover (C:=zpowers (cross x y)) (mem_zpowers _)
    intro z hz
    have hh : z ∈ f.ker := zpowers_le.mpr hc hz
    apply pair_of_trace f h hh
    change z^b ∈ (t : Set G)
    rw [he]
    obtain ⟨i,rfl⟩ := natPower hz
    rw [← pow_mul,mul_comm i,pow_mul]
    exact (zpowers w).pow_mem (linear f (f.ker.pow_mem hc b) hw hc') _

end
end MetaCsd
