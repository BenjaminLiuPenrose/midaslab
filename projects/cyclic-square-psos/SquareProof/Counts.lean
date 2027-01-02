module
public import SquareProof.Layers

@[expose] public section
namespace Square
open Subgroup Finset ArithmeticFunction
noncomputable section
open scoped Classical


theorem splitSize {u v m a b : ℕ} (hu : 0 < u) (hm : 0 < m)
    (co : u.Coprime v) (hab : a*b = u*(u*m))
    (ha : a ∣ u*m*v) (hb : b ∣ u*m*v) :
    ∃ d ∈ m.divisors, a = u*d ∧ b = u*(m/d) := by
  have aux {x y : ℕ} (hy : y ∣ u*m*v) (hxy : x*y = u*(u*m)) : u ∣ x := by
    apply co.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hu hm)
    rw [mul_comm _ u, ← hxy, show u*m*(x*v) = x*(u*m*v) by ring]
    exact mul_dvd_mul_left x hy
  obtain ⟨d,rfl⟩ := aux hb hab
  obtain ⟨e,rfl⟩ := aux ha ((mul_comm _ _).trans hab)
  have he : d*e = m := by
    apply Nat.eq_of_mul_eq_mul_left hu
    apply Nat.eq_of_mul_eq_mul_left hu
    rw [← hab]
    ring
  exact ⟨d,Nat.mem_divisors.mpr ⟨⟨e,he.symm⟩,hm.ne'⟩,rfl,by
    have hd := Nat.pos_of_dvd_of_pos (show d ∣ m from ⟨e,he.symm⟩) hm
    rw [← he, Nat.mul_div_cancel_left _ hd]⟩

variable (G : Type*) [CommGroup G]

abbrev Rank (k : ℕ) := {S : Subgroup (G × G) // Nat.card S = k}
def PSOS (X : Type*) [Group X] : Prop :=
  ∀ S : Subgroup X, Nat.card {T : Subgroup X // Nat.card T = Nat.card S} ∣ Nat.card X

variable [Finite G] {u v m : ℕ}

def assemble (hu : 0 < u) (hm : 0 < m) (co : u.Coprime v)
    (hn : Nat.card G = u*m*v) :
    (Σ d : ↥m.divisors, Piece G (u*d.val) (u*(m/d.val))) ≃ Rank G (u*(u*m)) :=
  Equiv.ofBijective (fun z => ⟨z.2.val,by
    rw [size, z.2.property.1, z.2.property.2, show u*z.1.val*(u*(m/z.1.val)) =
      u*(u*(z.1.val*(m/z.1.val))) by ring,
      Nat.mul_div_cancel' (Nat.mem_divisors.mp z.1.property).1]⟩) (by
    constructor
    · rintro ⟨d,S⟩ ⟨e,T⟩ h
      have he : S.val = T.val := congrArg Subtype.val h
      have hd : d = e := by
        apply Subtype.ext
        apply Nat.eq_of_mul_eq_mul_left hu
        rw [← S.property.1,← T.property.1,he]
      subst e
      exact congrArg (Sigma.mk d) (Subtype.ext he)
    · rintro ⟨S,hS⟩
      have hl := (left S).card_subgroup_dvd_card
      have hv := (vert S).card_subgroup_dvd_card
      rw [hn] at hl hv
      rw [size] at hS
      obtain ⟨d,hd,h1,h2⟩ := splitSize hu hm co hS hl hv
      exact ⟨⟨⟨d,hd⟩,⟨S,h1,h2⟩⟩,rfl⟩)

variable [IsCyclic G]

theorem count (hu : 0 < u) (hm : 0 < m) (co : u.Coprime v)
    (hn : Nat.card G = u*m*v) :
    Nat.card (Rank G (u*(u*m))) = sigma 1 m := by
  rw [← Nat.card_congr (assemble G hu hm co hn),Nat.card_sigma,sigma_one_apply,
    ← Finset.sum_attach m.divisors]
  apply Finset.sum_congr rfl
  intro d _
  have hd := (Nat.mem_divisors.mp d.property).1
  have ha : u*d.val ∣ Nat.card G := by
    rw [hn]
    exact (mul_dvd_mul_left u hd).trans (dvd_mul_right _ _)
  have hb : u*(m/d.val)*(v*d.val) = Nat.card G := by
    rw [hn,show u*(m/d.val)*(v*d.val) = u*(m/d.val*d.val)*v by ring,Nat.div_mul_cancel hd]
  rw [pieceCount G ha hb, Nat.gcd_mul_right,co.symm.gcd_eq_one,one_mul]

def Good (n : ℕ) : Prop := ∀ m, m ∣ n → sigma 1 m ∣ n^2

theorem criterion : PSOS (G × G) ↔ Good (Nat.card G) := by
  constructor
  · intro h m hm
    obtain ⟨v,hv⟩ := hm
    have hm' : 0 < m := Nat.pos_of_dvd_of_pos ⟨v,hv⟩ Nat.card_pos
    have eq := count G (u:=1) (v:=v) (by decide) hm' (Nat.coprime_one_left _) (by simpa using hv)
    simp only [one_mul] at eq
    obtain ⟨S,hS⟩ := subgroupOfSize G (show m ∣ Nat.card G from ⟨v,hv⟩)
    have t := h (S.prod ⊥)
    rw [Nat.card_congr (S.prodEquiv ⊥).toEquiv,Nat.card_prod,card_bot,mul_one,hS,
      Nat.card_prod] at t
    rw [← eq,sq]
    exact t
  · intro h S
    have hd := S.card_subgroup_dvd_card
    rw [Nat.card_prod] at hd
    obtain ⟨u,v,co,hs,hg⟩ := Nat.exists_coprime (Nat.card S) (Nat.card G)
    generalize Nat.gcd (Nat.card S) (Nat.card G) = l at hs hg
    have hl := Nat.pos_of_dvd_of_pos (show l ∣ Nat.card G by rw [hg]; exact dvd_mul_left _ _) Nat.card_pos
    have hu := Nat.pos_of_dvd_of_pos (show u ∣ Nat.card S by rw [hs]; exact dvd_mul_right _ _) Nat.card_pos
    have ud : u ∣ l := by
      rw [hs,hg,show v*l*(v*l) = v*v*l*l by ring] at hd
      exact (co.mul_right co).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hl hd)
    obtain ⟨m,rfl⟩ := ud
    have hm := Nat.pos_of_dvd_of_pos (dvd_mul_left m u) hl
    rw [mul_comm v] at hg
    rw [hs,Nat.card_prod,← sq]
    change Nat.card (Rank G (u*(u*m))) ∣ _
    rw [count G hu hm co hg]
    exact h m (by rw [hg];exact (dvd_mul_left _ _).trans (dvd_mul_right _ _))

end
end Square
