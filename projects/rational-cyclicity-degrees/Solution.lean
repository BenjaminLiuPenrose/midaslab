module
public import CyclicityProof.Parameters
public import CyclicityProof.Action

open ArithmeticFunction Filter Topology
namespace CycReal

@[expose] public noncomputable def degree (G : Type*) [Group G] : ℚ :=
  (cyc G : ℚ) / Nat.card (Subgroup G)

public theorem fraction {r s : ℕ} (hr : 0 < r) (lt : r < s) (co : r.Coprime s) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), s * cyc G = r * Nat.card (Subgroup G) := by
  obtain ⟨m,a,hm,cm,ha,h⟩ := parameters hr lt co
  have c2 : m.Coprime 2 := cm.of_dvd_right (by decide)
  obtain ⟨G,gr,fg,cg,num,cy⟩ := inversion hm ha c2
  rcases h with e|⟨b,hb,e⟩
  · exact ⟨G,gr,fg,by rwa [num,cy]⟩
  obtain ⟨H,gh,fh,ch,nu,c⟩ := auxiliary hb
  have cp : (Nat.card H).Coprime (Nat.card G) := by
    rw [cg,ch]
    apply Nat.Coprime.mul_left
    · exact ((cm.of_dvd_right (by decide : 7 ∣ 42)).symm).mul_right
        ((by decide : Nat.Coprime 7 2).pow_right _)
    · exact (((cm.of_dvd_right (by decide : 3 ∣ 42)).symm).mul_right
        ((by decide : Nat.Coprime 3 2).pow_right _)).pow_left _
  obtain ⟨u,v⟩ := prod_counts cp
  refine ⟨H × G, inferInstance, inferInstance, ?_⟩
  rw [u,v,nu,c,num,cy,← mul_assoc,← mul_assoc]
  exact e

public theorem rational (q : ℚ) (hq : 0 < q) (h1 : q ≤ 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), degree G = q := by
  rcases h1.eq_or_lt with he|lt
  · refine ⟨C 7,inferInstance,inferInstance,?_⟩
    have c : cyc (C 7) = Nat.card (Subgroup (C 7)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => inferInstance)
    rw [degree,c,he,div_self]
    exact_mod_cast (Nat.card_pos (α := Subgroup (C 7))).ne'
  have n := Rat.num_pos.mpr hq
  have d := q.den_pos
  have e : (q.num.natAbs : ℚ) / q.den = q := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos n,Rat.num_div_den]
  have l : q.num.natAbs < q.den := by
    have f := (div_lt_one (by positivity : 0 < (q.den : ℚ))).mp (e.trans_lt lt)
    exact_mod_cast f
  obtain ⟨G,g,h,eq⟩ := fraction (by omega : 0 < q.num.natAbs) l q.reduced
  refine ⟨G,g,h,?_⟩
  have pos := Nat.card_pos (α := Subgroup G)
  rw [degree, ← e,div_eq_div_iff (by positivity) (by positivity),mul_comm (cyc G : ℚ)]
  exact_mod_cast eq

public theorem density (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (_ : ∀ n, Finite (G n)),
      Tendsto (fun n => (degree (G n) : ℝ)) atTop (𝓝 x) := by
  let S := {y : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G), (degree G : ℝ) = y}
  have hc : x ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨h0,h1⟩ := hx
    have lt : max 0 (x-ε) < min 1 (x+ε) := by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      constructor <;> constructor <;> linarith
    obtain ⟨q,hl,hu⟩ := exists_rat_btwn lt
    obtain ⟨hp,hl⟩ := max_lt_iff.mp hl
    obtain ⟨hq,hu⟩ := lt_min_iff.mp hu
    obtain ⟨G,g,h,e⟩ := rational q (by exact_mod_cast hp) (by exact_mod_cast hq.le)
    refine ⟨q, ⟨G,g,h,by rw [e]⟩, ?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  obtain ⟨y,hy,t⟩ := mem_closure_iff_seq_limit.mp hc
  change ∀ n, ∃ (G : Type) (_ : Group G) (_ : Finite G), (degree G : ℝ) = y n at hy
  choose G g f e using hy
  refine ⟨G,g,f,?_⟩
  exact t.congr (fun n => (e n).symm)

end CycReal
