module
public import SquareProof.Prefix

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


def allowed (lo m D : ℕ) : Finset ℕ :=
  (((spare m D).divisors.image (fun d => d-1)).filter fun p =>
    p.Prime ∧ lo < p ∧ (due m D = 1 ∨ p ≤ (due m D).minFac))

def choices (k lo m D : ℕ) : Finset (ℕ × ℕ) :=
  ((allowed lo m D) ×ˢ (Ico 1 (2^(k+1)-1))).filter fun z =>
    ¬ 2^(k+1) ∣ block z.1 z.2

def emit (m D : ℕ) : Finset ℕ := if D ∣ m^2 then {m} else ∅

def tree : ℕ → ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, m, D => emit m D
  | k+1, lo, m, D => emit m D ∪ (choices (k+1) lo m D).biUnion fun z =>
      tree k z.1 (m*z.1^z.2) (D*block z.1 z.2)

def answers (a : ℕ) := tree (2*a) 2 (2^a) (block 2 a)

variable {k lo m D n p e r : ℕ}

theorem emit_iff : n ∈ emit m D ↔ n = m ∧ D ∣ m^2 := by
  unfold emit
  split <;> simp_all

theorem choice_data (h : (p,e) ∈ choices k lo m D) : p.Prime ∧ lo < p ∧ 0 < e := by
  simp only [choices,allowed,mem_filter,mem_product,mem_Ico] at h
  exact ⟨h.1.1.2.1,h.1.1.2.2.1,h.1.2.1⟩

theorem can_choose (hm : 0 < m) (hp : p.Prime) (hl : 2 ≤ lo) (h : lo < p)
    (he : 0 < e) (hr : Above p r)
    (hw : D*block p e ∣ m^2*(p^e*r)^2)
    (ht : ¬ 2^(k+1) ∣ block p e) :
    (p,e) ∈ choices k lo m D := by
  have hpe := lt_of_le_of_lt hl h
  have hv : p+1 ∣ spare m D := available hm
    ((mul_dvd_mul_left D (first he)).trans hw) (next_factor hr hp hpe e)
  have hs : spare m D ≠ 0 := (Nat.div_pos
    (Nat.le_of_dvd (pow_pos hm _) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left D (pow_pos hm 2))).ne'
  have ht' : e+1 < 2^(k+1) :=
    lt_of_not_ge fun h' => ht (budget (hp.odd_of_ne_two hpe.ne') h')
  simp only [choices,allowed,mem_filter,mem_product,mem_Ico]
  refine ⟨⟨⟨Finset.mem_image.mpr ⟨p+1,Nat.mem_divisors.mpr ⟨hv,hs⟩,rfl⟩,
    hp,h,?_⟩,he,by omega⟩,ht⟩
  by_cases ho : due m D = 1
  · exact Or.inl ho
  right
  have h' : Above (p-1) (p^e*r) := by
    intro q hq hd
    rcases hq.dvd_mul.mp hd with h1|h1
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
      omega
    · exact lt_trans (by omega) (hr q hq h1)
  have := forced hm hw h' _ (Nat.minFac_prime ho) (Nat.minFac_dvd _)
  omega

theorem finish (k lo : ℕ) (h : D ∣ m^2) : m ∈ tree k lo m D := by
  cases k with
  | zero => exact emit_iff.mpr ⟨rfl,h⟩
  | succ k => rw [tree]; exact mem_union_left _ (emit_iff.mpr ⟨rfl,h⟩)

theorem sound (hm : 0 < m) (hlo : Below lo m) (hn : n ∈ tree k lo m (L m)) :
    Good n ∧ ∃ r, Above lo r ∧ n = m*r := by
  induction k generalizing lo m with
  | zero =>
    obtain ⟨rfl,h⟩ := emit_iff.mp hn
    exact ⟨(good_iff hm).mpr h,1,fun _ hp hd => (hp.not_dvd_one hd).elim,(mul_one _).symm⟩
  | succ k ih =>
    rw [tree,mem_union,mem_biUnion] at hn
    rcases hn with h|⟨⟨p,e⟩,hz,hz'⟩
    · obtain ⟨rfl,h'⟩ := emit_iff.mp h
      exact ⟨(good_iff hm).mpr h',1,fun _ hp hd => (hp.not_dvd_one hd).elim,(mul_one _).symm⟩
    obtain ⟨hp,hl,_⟩ := choice_data hz
    have co := (hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ m from
      fun d => hl.not_ge (hlo p hp d))).symm.pow_right e
    have eq := L_mul hm (pow_pos hp.pos e) co
    rw [L_pow hp] at eq
    change n ∈ tree k p (m*p^e) (L m * block p e) at hz'
    rw [← eq] at hz'
    obtain ⟨hg,r,ha,he⟩ := ih (Nat.mul_pos hm (pow_pos hp.pos e)) (below_mul hlo hl hp e) hz'
    refine ⟨hg,p^e*r,?_,he.trans (mul_assoc _ _ _)⟩
    intro q hq hd
    rcases hq.dvd_mul.mp hd with h|h
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)]
    · exact hl.trans (ha q hq h)

end
end Square
