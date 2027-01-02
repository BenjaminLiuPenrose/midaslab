module
public import CoverProof.Epis

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {ι : Type*} [Fintype ι] (Q : ι → Type*) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]

def Table (G : Type*) [Group G] [Finite G] (n : ℕ) :=
  ∀ N : Subgroup G, N.index ≤ n → ∃! i, Presents N (Q i)

theorem by_table {m n : ℕ} (hm : m ≤ n) (ht : Table Q G n)
    (v : Subgroup G → ℕ) (w : ι → ℕ)
    (he : ∀ (N : Subgroup G) (i : ι), Presents N (Q i) → v N = w i) :
    (∑ N ∈ bounded G m, v N) =
      ∑ i, if Nat.card (Q i) ≤ m then mult G (Q i) * w i else 0 := by
  have h (N : Subgroup G) (hN : N ∈ bounded G m) :
      v N = ∑ i, if Presents N (Q i) then w i else 0 := by
    obtain ⟨i,hi,hu⟩ := ht N ((mem_bounded.mp hN).trans hm)
    rw [sum_eq_single i]
    · simp [hi,he _ _ hi]
    · intro j _ hj
      simp [show ¬Presents N (Q j) from fun h' => hj (hu _ h')]
    · simp
  rw [sum_congr rfl h,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,smul_eq_mul]
  have hidx (N : Subgroup G) (h : Presents N (Q i)) : N.index = Nat.card (Q i) := by
    obtain ⟨f,hf,rfl⟩ := h
    exact epi_index f hf
  split
  next hi =>
    have eq : (bounded G m).filter (fun N => Presents N (Q i)) =
        (allSubs G).filter (fun N => Presents N (Q i)) := by
      ext N
      simp only [mem_filter,mem_bounded,all_mem,true_and]
      exact and_iff_right_of_imp fun hN => (hidx _ hN).trans_le hi
    rw [eq,multiplicity]
  next hi =>
    have eq : (bounded G m).filter (fun N => Presents N (Q i)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro N hN
      obtain ⟨h1,h2⟩ := mem_filter.mp hN
      exact hi ((hidx _ h2).symm.trans_le (mem_bounded.mp h1))
    rw [eq,card_empty,zero_mul]

def tableSum (G : Type*) [Group G] (m : ℕ) (w : ι → ℕ) :=
  ∑ i, if Nat.card (Q i) ≤ m then mult G (Q i) * w i else 0

def allow (G : Type*) (b : Prop) (i : ι) := b ∨ Nat.card (Q i) ≠ Nat.card G

theorem core_table {r j n : ℕ} (hb : r.factorial^j ≤ n) (ht : Table Q G n) (b : Prop) :
    (covers (low r (pool G b)) j).card = tableSum Q G (r.factorial^j)
      (fun i => exactCount (Q i) (allow Q G b i) r j) := by
  rw [by_joint]
  apply by_table Q hb ht
  intro N i h
  obtain ⟨f,hf,rfl⟩ := h
  rw [kernel_count f hf,epi_bot f hf]
  rfl

theorem low_table {r n : ℕ} (hb : r.factorial ≤ n) (ht : Table Q G n) (b : Prop) :
    (low r (pool G b)).card = tableSum Q G r.factorial (fun i =>
      if Nat.card (Q i) ≠ 1 ∧ allow Q G b i then 1 else 0) := by
  have e : low r (pool G b) = (bounded G r.factorial).filter fun H => H ∈ pool G b := by
    ext H
    rw [mem_low,mem_filter,mem_bounded,and_comm]
  rw [e,card_eq_sum_ones,sum_filter]
  apply by_table Q hb ht
  intro N i h
  obtain ⟨f,hf,rfl⟩ := h
  simp only [mem_pool,allow,epi_bot f hf]
  simp only [ne_eq,← Subgroup.index_eq_one,epi_index f hf]
  split <;> rename_i h <;> simp [h]

def bound (r : ℕ) := r.factorial^r.succ

def evaluation (G : Type*) [Group G] (L : ℕ) (b : Prop) (r : ℕ) :=
  let M := tableSum Q G r.factorial (fun i =>
    if Nat.card (Q i) ≠ 1 ∧ allow Q G b i then 1 else 0)
  ∑ j ∈ range (r+1), tableSum Q G (r.factorial^j)
      (fun i => exactCount (Q i) (allow Q G b i) r j) * (L-M).choose (r-j)

theorem evaluate (r : ℕ) (b : Prop) (ht : Table Q G (bound r)) :
    number G b r = evaluation Q G (pool G b).card b r := by
  rw [number,split_size,evaluation]
  have hp := Nat.factorial_pos r
  have hb : r.factorial ≤ bound r := Nat.le_self_pow (by omega : r.succ ≠ 0) _
  rw [low_table Q hb ht]
  apply sum_congr rfl
  intro j hj
  rw [core_table Q (Nat.pow_le_pow_right hp (mem_range.mp hj).le) ht]

end
end SubCovers
