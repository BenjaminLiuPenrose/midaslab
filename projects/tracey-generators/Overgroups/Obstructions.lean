module

public import Overgroups.Permutation

@[expose] public section

/-!
# Two reductions for generators of minimally transitive permutation groups

The two hypotheses below are propositions. The general theorem in this file
requires proofs of both. Neither enters the solvable result.
-/

namespace Overgroups
open Subgroup
open scoped Pointwise

/-- A faithful irreducible abelian normal p-group in a split nonsolvable group
has fewer than its order many conjugacy classes of complements under its own
conjugation action. This is the complement formulation of the needed bound
for the first cohomology group. -/
def ComplementClassBound : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    ∀ (N M : Subgroup G) [N.Normal] [IsMulCommutative N] (p : ℕ),
    p.Prime → IsPGroup p N → N ≠ ⊥ → N.IsComplement' M →
    centralizer (N : Set G) = N →
    (∀ U : Subgroup G, U ≤ N → M ≤ normalizer (U : Set G) → U = ⊥ ∨ U = N) →
    ∃ S : Set (Subgroup G), Nat.card S < Nat.card N ∧
      ∀ K : Subgroup G, N.IsComplement' K →
      ∃ R ∈ S, ∃ n : N, R.map (MulAut.conj (n : G)).toMonoidHom = K

/-- A remaining generation problem in the absence of abelian normal subgroups.
The action is faithful, and generators of the required length are already
available modulo every nontrivial normal subgroup. -/
def NonabelianGeneration : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G], ¬ Group.IsSolvable G →
    (∀ U : Subgroup G, U.Normal → IsMulCommutative U → U = ⊥) →
    ∀ (H : Subgroup G), RigidOver ⊥ H →
    (∀ U : Subgroup G, U.Normal → U ≤ H → U = ⊥) →
    ∀ b : ℕ, (∀ p, H.index.factorization p ≤ b) →
    (∀ U : Subgroup G, U.Normal → U ≠ ⊥ → ∃ g : Fin (b + 1) → G, Relative U ⊤ g) →
    ∃ g : Fin (b + 1) → G, Relative ⊥ ⊤ g

variable {G : Type} [Group G] [Finite G]

private theorem central_layer (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (h : centralizer (N : Set G) ≠ N) :
    ∃ A : Subgroup G, A.Normal ∧ N < A ∧
      (∀ U : Subgroup G, U.Normal → N ≤ U → U ≤ A → U = N ∨ U = A) ∧
      A ≤ centralizer (N : Set G) := by
  let C := centralizer (N : Set G)
  let s := {U : Subgroup G | U.Normal ∧ N < U ∧ U ≤ C}
  obtain ⟨A,⟨ha,hn,hc⟩,hm⟩ := Set.Finite.exists_minimalFor id s (Set.toFinite _)
    ⟨C,inferInstance,lt_of_le_of_ne N.le_centralizer (Ne.symm h),le_rfl⟩
  refine ⟨A,ha,hn,?_,hc⟩
  intro U hu hnu hua
  by_cases h : U = N
  · exact Or.inl h
  exact Or.inr (le_antisymm hua (hm ⟨hu,lt_of_le_of_ne hnu (Ne.symm h),hua.trans hc⟩ hua))

private theorem count_faithful (coh : ComplementClassBound) (hsol : ¬ Group.IsSolvable G)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} (hp : p.Prime)
    (hn : IsPGroup p N) (hne : N ≠ ⊥)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (he : centralizer (N : Set G) = N) :
    Nat.card {M : Subgroup G // N.IsComplement' M} < Nat.card N ^ 2 := by
  classical
  let W := {M : Subgroup G // N.IsComplement' M}
  cases isEmpty_or_nonempty W with
  | inl hw =>
    exact (show Nat.card W = 0 by simp).trans_lt (pow_pos Nat.card_pos _)
  | inr hw =>
    obtain ⟨M,hm⟩ := hw
    have hi (U : Subgroup G) (hu : U ≤ N) (hm' : M ≤ normalizer (U : Set G)) :
        U = ⊥ ∨ U = N := by
      apply hmin U _ hu
      rw [← normalizer_eq_top_iff, ← top_le_iff]
      exact hm.sup_eq_top.ge.trans (sup_le ((N.le_centralizer.trans (centralizer_le
        (show (U : Set G) ⊆ N from hu))).trans (centralizer_le_normalizer _)) hm')
    obtain ⟨S,hc,hS⟩ := coh G hsol N M p hp hn hne hm he hi
    choose R hR n hn using fun K : W => hS K.val K.property
    let code : W → S × N := fun K => (⟨R K,hR K⟩,n K)
    have inj : Function.Injective code := by
      intro A B hab
      have h₁ : R A = R B := congrArg (fun z : S × N => z.1.val) hab
      have h₂ : n A = n B := congrArg (fun z : S × N => z.2) hab
      apply Subtype.ext
      rw [← hn A, ← hn B, h₁, h₂]
    refine (Nat.card_le_card_of_injective code inj).trans_lt ?_
    rw [Nat.card_prod,pow_two]
    exact Nat.mul_lt_mul_of_pos_right hc Nat.card_pos

/-- For arbitrary groups the cohomological input is used only when N is its
own centralizer. Every other case reduces to a strictly smaller quotient. -/
theorem count_of_classes (coh : ComplementClassBound)
    (N X : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} (hp : p.Prime)
    (hn : IsPGroup p N) (hne : N ≠ ⊥)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N)
    (hx : N ≤ X) (hs : RigidOver N X) :
    Nat.card {M : Subgroup G // N.IsComplement' M} < Nat.card N ^ (X.index.factorization p + 2) := by
  classical
  generalize hcard : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hsol : Group.IsSolvable G
    · exact (rigid_complement_count N X hp hn hmin hx hs).trans_lt
        (Nat.pow_lt_pow_right ((N.one_lt_card_iff_ne_bot).mpr hne) (by omega))
    by_cases he : centralizer (N : Set G) = N
    · exact (count_faithful coh hsol N hp hn hne hmin he).trans_le
        (Nat.pow_le_pow_right Nat.card_pos (by omega))
    obtain ⟨A,hA,ha,hamin,hcen⟩ := central_layer N he
    let f := fun M : {M : Subgroup G // N.IsComplement' M} => A ⊓ M.val
    obtain ⟨hcount,hdiv⟩ := count_restrictions N A hmin ha hamin hcen
    let k := Nat.card (Set.range f)
    let d := if 1 < k then 1 else 0
    let b := X.index.factorization p + 2 - d
    have hk : k ≤ Nat.card N ^ d := by
      dsimp [d]
      split
      · rw [pow_one]
        exact hcount
      · rw [pow_zero]
        omega
    have hb : d + b = X.index.factorization p + 2 := by
      unfold b d
      split <;> omega
    refine (cardinal_by_fibers f (Nat.card N ^ b - 1) ?_).trans_lt ?_
    swap
    · exact (Nat.mul_le_mul_right _ hk).trans_lt
        ((Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (pow_pos Nat.card_pos b) Nat.one_pos)
          (pow_pos Nat.card_pos d)).trans_eq (by rw [← pow_add, hb]))
    intro R hR
    obtain ⟨hRn,hRne,hr,hd⟩ := restriction_fiber N A ha hcen R hR
    let π := QuotientGroup.mk' R
    have hm : N.map π ≠ ⊥ := by
      intro h
      have hnr := ((N.map_eq_bot_iff).mp h).trans (show π.ker ≤ R from
        (QuotientGroup.ker_mk' R).le)
      exact hne ((inf_of_le_left hnr).symm.trans hd.eq_bot)
    have hlt : Nat.card (G ⧸ R) < n := (quotient_smaller R hRne).trans_eq hcard
    have hi := ih _ hlt (N.map π) (X.map π) (hn.map π) hm (min_image N R hmin)
      (map_mono hx) (rigid_image N X R hs) rfl
    rw [quotient_index] at hi
    have hj : (X ⊔ R).index.factorization p + 2 ≤ b := by
      dsimp [b,d]
      split
      · rename_i hmany
        have hdrop := restriction_drop N X A R hp hn hx hs hr hd (hdiv hmany)
        omega
      · have hle := (Nat.factorization_le_iff_dvd (X ⊔ R).index_ne_zero X.index_ne_zero).mpr
          (Subgroup.index_dvd_of_le le_sup_left) p
        omega
    have hlt' := hi.trans_le
      ((Nat.pow_le_pow_left (Nat.le_of_dvd Nat.card_pos (N.card_map_dvd π)) _).trans
        (Nat.pow_le_pow_right Nat.card_pos hj))
    exact (restriction_inj N A R).trans (Nat.le_sub_one_of_lt hlt')

private theorem abelian_piece (D : Subgroup G) [D.Normal] [IsMulCommutative D]
    (hd : D ≠ ⊥) :
    ∃ (N : Subgroup G) (p : ℕ), N ≠ ⊥ ∧ N.Normal ∧ IsMulCommutative N ∧
      p.Prime ∧ IsPGroup p N ∧
      ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N := by
  classical
  let s : Set (Subgroup G) := {U | U.Normal ∧ U ≠ ⊥ ∧ U ≤ D}
  obtain ⟨N, ⟨hN,hne,hND⟩, hmin⟩ := Set.Finite.exists_minimalFor id s (Set.toFinite _)
    ⟨D,inferInstance,hd,le_rfl⟩
  have hminimal (U : Subgroup G) (hu : U.Normal) (h : U ≤ N) : U = ⊥ ∨ U = N := by
    by_cases h0 : U = ⊥
    · exact Or.inl h0
    exact Or.inr (le_antisymm h (hmin ⟨hu,h0,h.trans hND⟩ h))
  have hc : IsMulCommutative N :=
    le_centralizer_iff_isMulCommutative.mp
      (hND.trans (D.le_centralizer.trans (centralizer_le (show (N : Set G) ⊆ D from hND))))
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.card_eq_one.mp hne)
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p N := Classical.arbitrary _
  have hchar : (P : Subgroup N).Characteristic := P.characteristic_of_normal (normal_of_isMulCommutative _)
  have he : (P : Subgroup N).map N.subtype = N := by
    refine (hminimal _ inferInstance (map_subtype_le (P : Subgroup N))).resolve_left ?_
    intro hb
    exact P.ne_bot_of_dvd_card hd (map_injective N.subtype_injective (hb.trans (Subgroup.map_bot _).symm))
  have ht : (P : Subgroup N) = ⊤ :=
    map_injective N.subtype_injective (by rw [he, Subgroup.map_top, range_subtype])
  refine ⟨N, p, hne, hN, hc, hp, IsPGroup.of_card (n := (Nat.card N).factorization p) ?_, hminimal⟩
  simpa only [ht, card_top] using P.card_eq_multiplicity


/-- Lift from all proper quotients. Every abelian chief factor is handled
using the complement estimate, so the residual generation hypothesis is
needed only if there are no nontrivial abelian normal subgroups at all. -/
theorem rigid_of_obstructions (coh : ComplementClassBound) (na : NonabelianGeneration)
    (H : Subgroup G) (hs : RigidOver ⊥ H) (b : ℕ)
    (hb : ∀ p, H.index.factorization p ≤ b) :
    ∃ g : Fin (b + 1) → G, Relative ⊥ ⊤ g := by
  classical
  generalize hcard : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hsol : Group.IsSolvable G
    · exact rigid_generators H hs b hb
    cases subsingleton_or_nontrivial G with
    | inl h =>
      exact ⟨fun _ => 1, fun _ => trivial, fun U _ _ x _ =>
        (Subsingleton.elim (1 : G) x) ▸ U.one_mem⟩
    | inr ht =>
      have mods (N : Subgroup G) (hn : N.Normal) (hne : N ≠ ⊥) :
          ∃ g : Fin (b+1) → G, Relative N ⊤ g := by
        let q := QuotientGroup.mk' N
        have hlt : Nat.card (G ⧸ N) < n := (quotient_smaller N hne).trans_eq hcard
        have hq : RigidOver ⊥ (H.map q) := by
          simpa only [Subgroup.map_bot] using rigid_image ⊥ H N hs
        have hb' : ∀ p, (H.map q).index.factorization p ≤ b := by
          have hd := (Nat.factorization_le_iff_dvd (H ⊔ N).index_ne_zero H.index_ne_zero).mpr
            (Subgroup.index_dvd_of_le le_sup_left)
          rw [quotient_index]
          exact fun p => (hd p).trans (hb p)
        obtain ⟨x,hx⟩ := ih _ hlt (H.map q) hq hb' rfl
        have hx' : Relative ((⊥ : Subgroup G).map q) ⊤ x := by rwa [Subgroup.map_bot]
        simpa only [bot_sup_eq] using lift_quotient ⊥ N hx'
      by_cases hcore : ∀ U : Subgroup G, U.Normal → U ≤ H → U = ⊥
      · by_cases hsem : ∀ U : Subgroup G, U.Normal → IsMulCommutative U → U = ⊥
        · exact na G hsol hsem H hs hcore b hb mods
        push Not at hsem
        obtain ⟨D,hD,hDc,hne⟩ := hsem
        obtain ⟨N,p,hne,hN,hc,hp,hn,hmin⟩ := abelian_piece D hne
        obtain ⟨f,hf⟩ := mods N hN hne
        have hNH : ¬ N ≤ H := fun h => hne (hcore N hN h)
        have hdrop := (exponent_drop H N hp hn hNH).trans_le (hb p)
        have hbound := count_of_classes coh N (H ⊔ N) hp hn hne hmin le_sup_right
          (rigid_enlarge H N hs)
        apply lift_relative N ⊥ hmin f (by rwa [bot_sup_eq])
        have hle : Nat.card {M : Subgroup G // ⊥ ≤ M ∧ N.IsComplement' M} ≤
            Nat.card {M : Subgroup G // N.IsComplement' M} := by
          exact Nat.card_le_card_of_injective (fun M => ⟨M.val,M.property.2⟩)
            (fun _ _ h => Subtype.ext (congrArg (fun M : {M : Subgroup G // N.IsComplement' M} => M.val) h))
        exact (hle.trans_lt hbound).trans_le (Nat.pow_le_pow_right Nat.card_pos (by omega))
      · push Not at hcore
        obtain ⟨N,hN,hNH,hne⟩ := hcore
        obtain ⟨f,hf⟩ := mods N hN hne
        refine ⟨f,hf.1,?_⟩
        intro U _ hu
        have hprod : U ⊔ N = ⊤ := top_unique
          (hf.2 _ le_sup_right (fun i => (show U ≤ U ⊔ N from le_sup_left) (hu i)))
        apply le_of_eq
        symm
        apply hs U bot_le
        intro g
        have hmem : g ∈ (↑(U ⊔ N) : Set G) := by rw [hprod]; exact mem_top _
        rw [mul_normal] at hmem
        obtain ⟨u,hu',a,ha,rfl⟩ := hmem
        exact ⟨a,hNH ha,by simpa using hu'⟩

/-- The general permutation theorem follows from the two stated inputs. -/
theorem tracey_of_obstructions (coh : ComplementClassBound)
    (na : NonabelianGeneration) : Tracey := by
  intro X _ _ M hm b hb
  exact at_stabilizer M hm b hb (fun H hs => rigid_of_obstructions coh na H hs b)

end Overgroups
