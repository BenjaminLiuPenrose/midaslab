module
public import ExponentProof.Defs
public import ExponentProof.Weight

@[expose] public section
namespace ExpClasses
open Monoid Subgroup

variable {G : Type*} [Group G] [Finite G] {a b c : ℕ}

omit [Finite G] in
theorem Step.link (s : Step G a b) : Link G a b := by
  obtain ⟨u,x,_,e,h,_,_,_,f⟩ := s
  exact ⟨_,_,closure_mono (Set.subset_insert x _),exact_exp e (Set.Subset.refl _) h,f⟩

theorem extend (ab : Link G a b) (lt : a < b) : ∃ d, a < d ∧ Step G a d ∧ Link G d b := by
  have nd : ¬ b ∣ a := fun d => lt.ne (Nat.dvd_antisymm ab.dvd d)
  have ha := ab.left.pos
  obtain ⟨H,K,h,rfl,rfl⟩ := ab
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at nd
  push Not at nd
  obtain ⟨p,k,hp,d,nd⟩ := nd
  obtain ⟨u,e,lu⟩ := choose_frame H
  obtain ⟨⟨x,hx⟩,ox⟩ := hp.exists_orderOf_eq_pow_factorization_exponent K
  rw [Subgroup.orderOf_mk] at ox
  have nx : ¬ orderOf x ∣ exponent H := by
    rw [ox]
    exact fun dv => nd ((pow_dvd_pow p
      ((hp.pow_dvd_iff_le_factorization exponent_ne_zero_of_finite).mp d)).trans dv)
  let D := closure (insert x (Set.range u))
  have le : D ≤ K := (closure_le K).mpr (Set.insert_subset hx (Set.Subset.trans lu h))
  have dl : Link G (exponent D) (exponent K) := ⟨D,K,le,rfl,rfl⟩
  have xd : orderOf x ∣ exponent D := by
    have m : x ∈ D := subset_closure (Set.mem_insert x _)
    simpa only [Subgroup.orderOf_mk] using order_dvd_exponent (⟨x,m⟩ : D)
  have eq : orderOf x = p ^ (exponent D).factorization p := by
    rw [ox] at xd ⊢
    exact Nat.dvd_antisymm (pow_dvd_pow p
      ((hp.pow_dvd_iff_le_factorization dl.left.pos.ne').mp xd))
      (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization dl.right.pos.ne').mp
        ((hp.pow_dvd_iff_le_factorization dl.left.pos.ne').mpr le_rfl |>.trans dl.dvd)))
  have s : Step G (exponent H) (exponent D) := ⟨u,x,p,e,bounded lu,hp,eq,nx,rfl⟩
  exact ⟨_,lt_of_le_of_ne (Nat.le_of_dvd dl.left.pos s.link.dvd) (fun f => nx (f ▸ xd)),s,dl⟩

theorem local_iff (G : Type*) [Group G] [Finite G] : Partial G ↔ LocalTest G := by
  constructor
  · intro h a b _ _ s c hc
    exact compatibility.mp (h.2.2 s.link (compatibility.mpr hc))
  intro h
  refine ⟨fun ha => ha.refl,fun ha hb => ha.antisymm hb,?_⟩
  intro a b c ab bc
  suffices key : ∀ n a b c : ℕ, b-a = n → Link G a b → Link G b c → Link G a c from
    key _ a b c rfl ab bc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c en ha hb
    by_contra miss
    obtain ⟨m,lt,_,_,_,l⟩ := gap ha hb miss
    obtain ⟨d,ad,s,db⟩ := extend ha lt
    have dc := ih (b-d) (by omega) d b c rfl db hb
    have wd : weight d ≤ weight b := by
      rcases (Nat.le_of_dvd db.right.pos db.dvd).eq_or_lt with e|le
      · rw [e]
      exact (strict db.dvd le).le
    exact miss (compatibility.mpr (h a d m (by omega) s (compatibility.mp dc)))

end ExpClasses
