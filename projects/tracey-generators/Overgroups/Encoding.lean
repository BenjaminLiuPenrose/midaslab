module

public import Overgroups.Generators

@[expose] public section

/-! A uniform code for each intermediate subgroup. All cosets in the code
are taken modulo H, independent of the subgroup being encoded. -/
noncomputable section
namespace Overgroups
variable {G : Type} [Group G] [Finite G]

theorem encode_bound (H : Subgroup G) (s : Finset ℕ) (a r : ℕ)
    (hs : s ⊆ H.index.primeFactors)
    (ha : ∀ p ∈ s, H.index.factorization p ≤ a)
    (options : ∀ p : ℕ, p.Prime → ∃ D : Set (Subgroup G),
      Nat.card D ^ 4 ≤ H.index ^ 4 * (p ^ (H.index.factorization p)) ^ (H.index.factorization p) ∧
      ∀ K : Subgroup G, H ≤ K → ∃ Q ∈ D, Q ≤ K ∧ ¬ p ∣ Q.relIndex K)
    (finish : ∀ L K : Subgroup G, H ≤ L → L ≤ K → (∀ p ∈ s, ¬ p ∣ L.relIndex K) →
      ∃ g : Fin r → G, Relative L K g) :
    Nat.card (Set.Ici H) ^ 4 ≤ H.index ^ (a + 4*s.card + 4 * r) := by
  classical
  have aux (p : ℕ) : ∃ D : Set (Subgroup G), p ∈ s →
      Nat.card D ^ 4 ≤ H.index ^ 4 * (p ^ (H.index.factorization p)) ^ (H.index.factorization p) ∧
      ∀ K : Subgroup G, H ≤ K → ∃ Q ∈ D, Q ≤ K ∧ ¬ p ∣ Q.relIndex K := by
    by_cases hp : p ∈ s
    · obtain ⟨D,hD⟩ := options p (Nat.mem_primeFactors.mp (hs hp)).1
      exact ⟨D, fun _ => hD⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose D hD using aux
  let A := (p : s) → D p.val
  let base (x : A) : Subgroup G := H ⊔ ⨆ p : s, (x p).val
  have hl (x : A) : H ≤ base x := le_sup_left
  let B := Fin r → G ⧸ H
  let read (x : A × B) : Set.Ici H :=
    ⟨decode H (base x.1) x.2, (hl x.1).trans le_sup_left⟩
  have onto : Function.Surjective read := by
    rintro ⟨K,hK⟩
    have ex (p : s) : ∃ Q : D p.val, Q.val ≤ K ∧ ¬ p.val ∣ Q.val.relIndex K := by
      obtain ⟨Q, hQ, h⟩ := (hD p.val p.property).2 K hK
      exact ⟨⟨Q,hQ⟩, h⟩
    choose x hx using ex
    have hbase : base x ≤ K := sup_le hK (iSup_le fun p => (hx p).1)
    have nd (p : ℕ) (hp : p ∈ s) : ¬ p ∣ (base x).relIndex K := by
      have hxle : (x ⟨p,hp⟩).val ≤ base x :=
        (le_iSup (fun j : s => (x j).val) ⟨p,hp⟩).trans le_sup_right
      exact fun hd => (hx ⟨p,hp⟩).2 (hd.trans (Subgroup.relIndex_dvd_of_le_left K hxle))
    obtain ⟨g,hg⟩ := finish _ K (hl x) hbase nd
    exact ⟨(x, fun i => QuotientGroup.mk (g i)), Subtype.ext (decode_eq (hl x) hbase hg)⟩
  have h1 : Nat.card A ^ 4 ≤ H.index ^ (a + 4*s.card) := by
    have h := data_cost H.index_ne_zero hs ha (fun p => Nat.card (D p))
      (fun p hp => (hD p hp).1)
    unfold A
    rw [Nat.card_pi, s.prod_coe_sort (fun p => Nat.card (D p))]
    exact h
  have h2 : Nat.card B = H.index ^ r := by
    unfold B
    rw [Nat.card_fun, Nat.card_fin, Subgroup.index_eq_card]
  apply (Nat.pow_le_pow_left (Nat.card_le_card_of_surjective read onto) 4).trans
  rw [Nat.card_prod, mul_pow, h2, ← pow_mul, Nat.mul_comm r 4, pow_add H.index (a+4*s.card)]
  exact Nat.mul_le_mul_right _ h1

/-- Selected primes disappear from [K:L]. Its other prime powers divide those in [G:H]. -/
theorem tail_le (H L K : Subgroup G) (hHL : H ≤ L) (hLK : L ≤ K)
    {s : Finset ℕ} (h : ∀ p ∈ s, ¬ p ∣ L.relIndex K)
    (b : ℕ) (hb : ∀ p ∉ s, H.index.factorization p ≤ b) :
    ∀ p, (L.relIndex K).factorization p ≤ b := by
  have hd := (Subgroup.relIndex_dvd_index_of_le hLK).trans (Subgroup.index_dvd_of_le hHL)
  have hfac := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero H.index_ne_zero hd) H.index_ne_zero).mpr hd
  intro p
  by_cases hp : p ∈ s
  · rw [Nat.factorization_eq_zero_of_not_dvd (h p hp)]
    exact Nat.zero_le _
  exact (hfac p).trans (hb p hp)
end Overgroups
