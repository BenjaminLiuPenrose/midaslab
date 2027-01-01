module

public import PTProof.Product

@[expose] public section

/-!
The regular wreath product C₃ wr C₃, with the cyclic factor rotating a
triple of coordinates. Its cube roots of the identity can be counted by
separating the identity rotation from the two other rotations.
-/

noncomputable section
namespace PT

@[ext]
structure Wreath where
  v : ZMod 3 → ZMod 3
  b : ZMod 3
  deriving Fintype

namespace Wreath

instance : Group Wreath where
  one := ⟨0,0⟩
  mul x y := ⟨fun i => x.v i + y.v (i+x.b), x.b + y.b⟩
  inv x := ⟨fun i => -(x.v (i-x.b)), -x.b⟩
  one_mul x := by
    change (⟨fun i => 0 + x.v (i+0), 0+x.b⟩ : Wreath) = x
    simp
  mul_one x := by
    change (⟨fun i => x.v i + 0, x.b+0⟩ : Wreath) = x
    simp
  mul_assoc x y z := by
    ext i
    · change x.v i + y.v (i+x.b) + z.v (i+(x.b+y.b)) =
        x.v i + (y.v (i+x.b) + z.v (i+x.b+y.b))
      simp only [add_assoc]
    · exact add_assoc _ _ _
  inv_mul_cancel x := by
    ext i
    · change -x.v (i-x.b) + x.v (i+ -x.b) = 0
      rw [sub_eq_add_neg, neg_add_cancel]
    · exact neg_add_cancel _

theorem card : Nat.card Wreath = 81 := by
  let e : Wreath ≃ ((ZMod 3 → ZMod 3) × ZMod 3) :=
    ⟨fun x => (x.v,x.b),fun y => ⟨y.1,y.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod]
  rfl

private theorem triple (a : ZMod 3) : a+a+a = 0 :=
  (by decide : ∀ x : ZMod 3, x+x+x = 0) a

theorem cube (x : Wreath) :
    x^3 = ⟨fun i => x.v i + x.v (i+x.b) + x.v (i+x.b+x.b), 0⟩ := by
  rw [pow_succ, pow_two]
  ext i
  · change x.v i + x.v (i+x.b) + x.v (i+(x.b+x.b)) = _
    simp only [add_assoc]
  · exact triple x.b

theorem cube_of_zero (x : Wreath) (hb : x.b = 0) : x^3 = 1 := by
  rw [cube]
  ext i
  · change x.v i + x.v (i+x.b) + x.v (i+x.b+x.b) = 0
    simp only [hb, add_zero, triple]
  · rfl

theorem ninth (x : Wreath) : x^9 = 1 := by
  rw [show 9 = 3*3 by rfl,pow_mul]
  apply cube_of_zero
  rw [cube]

def total (v : ZMod 3 → ZMod 3) := v 0 + v 1 + v 2

private theorem total_rotate (v : ZMod 3 → ZMod 3) (i b : ZMod 3) (hb : b ≠ 0) :
    v i + v (i+b) + v (i+b+b) = total v := by
  have h : ∀ i b : ZMod 3, b ≠ 0 →
      (i=0 ∧ i+b=1 ∧ i+b+b=2) ∨ (i=0 ∧ i+b=2 ∧ i+b+b=1) ∨
      (i=1 ∧ i+b=0 ∧ i+b+b=2) ∨ (i=1 ∧ i+b=2 ∧ i+b+b=0) ∨
      (i=2 ∧ i+b=0 ∧ i+b+b=1) ∨ (i=2 ∧ i+b=1 ∧ i+b+b=0) := by decide
  unfold total
  rcases h i b hb with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩ <;>
    rw [g,f,e] <;> ac_rfl

theorem cube_ne_iff (x : Wreath) : x^3 ≠ 1 ↔ x.b ≠ 0 ∧ total x.v ≠ 0 := by
  constructor
  · intro h
    have hb : x.b ≠ 0 := fun e => h (cube_of_zero x e)
    refine ⟨hb, fun hv => h ?_⟩
    rw [cube]
    ext i
    · exact (total_rotate x.v i x.b hb).trans hv
    · rfl
  · rintro ⟨hb,hv⟩ h
    rw [cube] at h
    apply hv
    exact (total_rotate x.v 0 x.b hb).symm.trans (congrArg (fun y : Wreath => y.v 0) h)

private theorem coords (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (by decide : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2) i

private def make (a b c : ZMod 3) : ZMod 3 → ZMod 3 :=
  fun i => if i = 0 then a else if i = 1 then b else c - (a+b)

private theorem make_total (a b c : ZMod 3) : total (make a b c) = c := by
  have h : (2 : ZMod 3) ≠ 0 := by decide
  have h' : (2 : ZMod 3) ≠ 1 := by decide
  simp [total, make, h, h']

/-- Two free coordinates and a prescribed nonzero sum determine the triple.
The rotation can be either of the two nonidentity rotations. -/
theorem nonroots : Nat.card {x : Wreath // x^3 ≠ 1} = 36 := by
  let B := {x : ZMod 3 // x ≠ 0}
  have hB : Nat.card B = 2 := by
    change Nat.card (({0} : Set (ZMod 3))ᶜ : Set (ZMod 3)) = _
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_zmod]
  let f : {x : Wreath // x^3 ≠ 1} → (ZMod 3 × ZMod 3 × B × B) :=
    fun x => (x.val.v 0, x.val.v 1, ⟨total x.val.v, ((cube_ne_iff _).mp x.property).2⟩,
      ⟨x.val.b, ((cube_ne_iff _).mp x.property).1⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      obtain ⟨h₀,h₁,hs,hb⟩ : x.val.v 0 = y.val.v 0 ∧ x.val.v 1 = y.val.v 1 ∧
          total x.val.v = total y.val.v ∧ x.val.b = y.val.b := by
        simpa only [f, B, Prod.mk.injEq, Subtype.mk.injEq] using he
      apply Subtype.ext
      ext i
      · rcases coords i with rfl|rfl|rfl
        · exact h₀
        · exact h₁
        · unfold total at hs
          rw [h₀,h₁] at hs
          exact add_left_cancel hs
      · exact hb
    · rintro ⟨a,b,⟨c,hc⟩,⟨r,hr⟩⟩
      have hx : (⟨make a b c,r⟩ : Wreath)^3 ≠ 1 :=
        (cube_ne_iff _).mpr ⟨hr, by change total (make a b c) ≠ 0; rwa [make_total]⟩
      refine ⟨⟨_, hx⟩,?_⟩
      simp only [f, Prod.mk.injEq, make_total]
      simp [make]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod,
    Nat.card_prod,hB,Nat.card_zmod]

end Wreath

abbrev SmallCore := Wreath × Multiplicative (ZMod 9)

theorem core_card : Nat.card SmallCore = 729 := by
  rw [SmallCore, Nat.card_prod, Wreath.card, card_cyc]

theorem core_exp : Monoid.exponent SmallCore = 9 := by
  unfold SmallCore
  rw [Monoid.exponent_prod,exponent_cyc,lcm_eq_nat_lcm]
  apply Nat.dvd_antisymm _ (Nat.dvd_lcm_right _ _)
  exact Nat.lcm_dvd (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr Wreath.ninth) (dvd_refl _)

theorem core_noncomm : ¬ IsMulCommutative SmallCore := by
  intro h
  let x : SmallCore := (⟨0,1⟩,1)
  let y : SmallCore := (⟨fun i => i,0⟩,1)
  have he := isMulCommutative_iff.mp h x y
  have h1 : (1 : ZMod 3) = 0 := congrArg (fun z : SmallCore => z.1.v 0) he
  exact one_ne_zero h1

private theorem nine_iff {G : Type} [Group G] (hg : Monoid.exponent G = 9) (x : G) :
    orderOf x = Monoid.exponent G ↔ x^3 ≠ 1 := by
  have hd := Monoid.order_dvd_exponent x
  rw [hg] at hd ⊢
  obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (show orderOf x ∣ 3 ^ 2 from hd)
  change orderOf x = 9 ↔ ¬ x^3 = 1
  rw [← orderOf_dvd_iff_pow_eq_one, h]
  interval_cases i <;> decide

private theorem root_sum (G : Type) [Group G] [Finite G] :
    Nat.card {x : G // x^3 = 1} + Nat.card {x : G // x^3 ≠ 1} = Nat.card G := by
  let A := {x : G | x^3 = 1}
  change Nat.card A + Nat.card (Aᶜ : Set G) = _
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_add_ncard_compl]

private theorem phi_roots {G : Type} [Group G] [Finite G] (he : Monoid.exponent G = 9) :
    Nat.card {x : G // x^3 = 1} + phiG G = Nat.card G := by
  unfold phiG
  rw [Nat.card_congr (Equiv.subtypeEquivRight (nine_iff he)), root_sum]

theorem core_phi : phiG SmallCore = 594 := by
  have hw := root_sum Wreath
  rw [Wreath.nonroots,Wreath.card] at hw
  have hc := phi_roots (exponent_cyc 9)
  rw [phiG_cyc,card_cyc,show Nat.totient 9 = 6 by decide] at hc
  have h := phi_roots core_exp
  have e : {x : SmallCore // x^3 = 1} ≃
      {x : Wreath // x^3 = 1} × {y : Multiplicative (ZMod 9) // y^3 = 1} :=
    (Equiv.subtypeEquivRight (q := fun x : SmallCore => x.1^3 = 1 ∧ x.2^3 = 1)
      (fun x => by simp only [Prod.ext_iff, pow_succ, pow_zero, Prod.fst_mul,
        Prod.snd_mul, Prod.fst_one, Prod.snd_one])).trans
      (Equiv.subtypeProdEquivProd (p := fun x : Wreath => x^3 = 1)
        (q := fun y : Multiplicative (ZMod 9) => y^3 = 1))
  rw [Nat.card_congr e,Nat.card_prod,core_card] at h
  have eq : Nat.card {x : Wreath // x^3 = 1} = 45 := by omega
  rw [eq] at h
  omega

end PT
