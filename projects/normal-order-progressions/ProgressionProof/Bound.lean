module
public import Mathlib
@[expose] public section
open Subgroup
namespace NormalAP
variable {G : Type*} [Group G] [Finite G]

def Occurs (G : Type*) [Group G] (m : ℕ) : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊤ ∧ Nat.card H = m

def Progression (G : Type*) [Group G] : Prop :=
  ∃ d k : ℕ, 0 < d ∧ ∀ m, Occurs G m ↔ ∃ i ≤ k, m = 1+i*d

omit [Finite G] in
lemma normalJoin {A B : Subgroup G} (a : A.Normal) (b : B.Normal) :
    (A ⊔ B).Normal := by
  apply normalizer_eq_top_iff.mp
  have h := inf_normalizer_le_normalizer_sup A B
  rw [normalizer_eq_top_iff.mpr a,normalizer_eq_top_iff.mpr b,inf_top_eq] at h
  exact top_unique h

omit [Finite G] in
lemma join_size {A B : Subgroup G} (a : A.Normal) (h : IsCompl A B) :
    Nat.card A * Nat.card B = Nat.card G := by
  have e : A.IsComplement' B := by
    apply isComplement'_of_disjoint_and_mul_eq_univ h.disjoint
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,hy,z,hz,eq⟩ := mem_sup_of_normal_left.mp
      (show x ∈ A ⊔ B by rw [h.sup_eq_top]; trivial)
    exact ⟨y,hy,z,hz,eq⟩
  exact e.card_mul_card

lemma force {x y m : ℕ} (hx : Occurs G x) (hy : Occurs G y) (hc : x.Coprime y)
    (big : m < x*y) (bound : ∀ z, Occurs G z → z ≤ m) : x*y = Nat.card G := by
  obtain ⟨A,a,_,rfl⟩ := hx
  obtain ⟨B,b,_,rfl⟩ := hy
  apply join_size a
  refine ⟨disjoint_of_coprime_natCard hc,?_⟩
  suffices A ⊔ B = ⊤ from codisjoint_iff.mpr this
  by_contra he
  have l := bound _ ⟨_,normalJoin a b,he,rfl⟩
  have d : Nat.card A * Nat.card B ∣ Nat.card (A ⊔ B : Subgroup G) :=
    hc.mul_dvd_of_dvd_of_dvd (card_dvd_of_le le_sup_left) (card_dvd_of_le le_sup_right)
  exact big.not_ge ((Nat.le_of_dvd Nat.card_pos d).trans l)

lemma consecutive (n d : ℕ) : (1+n*d).Coprime (1+(n+1)*d) := by
  rw [add_mul,one_mul,← add_assoc,Nat.coprime_self_add_right]
  induction n with
  | zero => simp
  | succ n ih => rw [add_mul,one_mul,← add_assoc,Nat.coprime_add_self_left]; exact ih

lemma length_bound {d k : ℕ} (hd : 0 < d)
    (e : ∀ m, Occurs G m ↔ ∃ i ≤ k, m = 1+i*d) : k ≤ 2 := by
  by_contra! bad
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le bad
  have b (z) (h : Occurs G z) : z ≤ 1+(3+n)*d := by
    obtain ⟨i,l,rfl⟩ := (e _).mp h
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _
  have a (i : ℕ) (l : i ≤ 3+n) : Occurs G (1+i*d) := (e _).mpr ⟨i,l,rfl⟩
  have t (i : ℕ) (l : n+1 ≤ i) (r : i ≤ n+2) :
      (1+i*d)*(1+(i+1)*d) = Nat.card G := by
    apply force (a i (by omega)) (a _ (by omega)) (consecutive _ _) _ b
    have p : 2 ≤ 1+i*d := by nlinarith
    have q := Nat.mul_le_mul_right (1+(i+1)*d) p
    nlinarith [Nat.mul_le_mul_right d l]
  have u := t (n+1) (by omega) (by omega)
  have v := t (n+2) (by omega) (by omega)
  have lt : 1+(n+1)*d < 1+(n+2+1)*d := by nlinarith
  exact (Nat.mul_lt_mul_of_pos_right lt (show 0 < 1+(n+2)*d by omega)).ne
    (u.trans (by rw [mul_comm]; exact v.symm))

end NormalAP
