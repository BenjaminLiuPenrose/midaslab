module

public import FactorProof.Base

@[expose] public section

noncomputable section

namespace Factor

variable {G Q : Type} [Group G] [Group Q] {q : G →* Q} {A B : Subgroup Q}

/- In a group of prime order, a single nonidentity element generates the whole group. -/
private theorem powers (hp : (Nat.card q.ker).Prime) {x y : G}
    (hx : x ∈ q.ker) (hx1 : x ≠ 1) (hy : y ∈ q.ker) : ∃ n : ℤ, x ^ n = y := by
  let : Fact (Nat.card q.ker).Prime := ⟨hp⟩
  have hn : (⟨x, hx⟩ : q.ker) ≠ 1 := fun he => hx1 (congrArg Subtype.val he)
  have hm : (⟨y, hy⟩ : q.ker) ∈ Subgroup.zpowers (⟨x, hx⟩ : q.ker) :=
    mem_zpowers_of_prime_card (p := Nat.card q.ker) rfl hn
  obtain ⟨n, he⟩ := Subgroup.mem_zpowers_iff.mp hm
  exact ⟨n, congrArg Subtype.val he⟩

private theorem nontrivial_ker (hp : (Nat.card q.ker).Prime) :
    ∃ x ∈ q.ker, x ≠ (1 : G) := by
  by_contra! hl
  have : Subsingleton q.ker := ⟨fun x y => Subtype.ext
    ((hl x x.property).trans (hl y y.property).symm)⟩
  exact hp.ne_one Nat.card_unique

/- A lift is either the full inverse image, or the graph of a section. -/
private def lifted {A : Subgroup Q} : Option (Sec q A) → Subgroup G
  | none => A.comap q
  | some s => s.val.range

private theorem lifted_map (hs : Function.Surjective q) (s : Option (Sec q A)) :
    (lifted s).map q = A := by
  ext a
  cases s with
  | none =>
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp h
      exact hx
    · intro ha
      obtain ⟨x, rfl⟩ := hs a
      exact Subgroup.mem_map.mpr ⟨x, ha, rfl⟩
  | some s =>
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp h
      obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp hx
      rw [s.property]
      exact b.property
    · intro ha
      let a' : A := ⟨a, ha⟩
      exact Subgroup.mem_map.mpr ⟨s.val a',
        MonoidHom.mem_range.mpr ⟨a', rfl⟩, s.property a'⟩

private theorem sec_injective (s : Sec q A) : Function.Injective s.val := by
  intro a b h
  apply Subtype.ext
  exact (s.property a).symm.trans ((congrArg q h).trans (s.property b))

private theorem lifted_card (hs : Function.Surjective q) (s : Option (Sec q A)) :
    Nat.card (lifted s) = liftSize s := by
  cases s with
  | some s =>
    exact Nat.card_congr (MonoidHom.ofInjective (sec_injective s)).symm.toEquiv
  | none =>
    choose t ht using hs
    let f : A × q.ker → A.comap q := fun xy =>
      ⟨t xy.1 * xy.2, Subgroup.mem_comap.mpr (by
        rw [map_mul, ht, MonoidHom.mem_ker.mp xy.2.property, mul_one]
        exact xy.1.property)⟩
    have hf (a : A) (k : q.ker) : q ↑(f (a, k)) = a := by
      change q (t a * k) = a
      rw [map_mul, ht, MonoidHom.mem_ker.mp k.property, mul_one]
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨a, k⟩ ⟨b, l⟩ h
        have he : a = b := Subtype.ext ((hf a k).symm.trans
          ((congrArg (fun u : A.comap q => q u) h).trans (hf b l)))
        subst b
        have hk : (k : G) = l := mul_left_cancel (a := t a) (congrArg Subtype.val h)
        exact Prod.ext rfl (Subtype.ext hk)
      · intro x
        have h : (t (q x))⁻¹ * x ∈ q.ker := MonoidHom.mem_ker.mpr (by
          rw [map_mul, map_inv, ht, inv_mul_cancel])
        refine ⟨(⟨q x, x.property⟩, ⟨_, h⟩), Subtype.ext ?_⟩
        exact mul_inv_cancel_left _ _
    exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_prod A q.ker)

private theorem none_ne_some (hp : (Nat.card q.ker).Prime) (s : Sec q A) :
    A.comap q ≠ s.val.range := by
  intro h
  obtain ⟨x, hx, hn⟩ := nontrivial_ker hp
  have hm : x ∈ A.comap q := Subgroup.mem_comap.mpr (by
    rw [MonoidHom.mem_ker.mp hx]; exact A.one_mem)
  rw [h] at hm
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hm
  have ha : a = 1 := Subtype.ext ((s.property a).symm.trans (MonoidHom.mem_ker.mp hx))
  exact hn (by rw [ha, map_one])

private theorem lifted_injective (hp : (Nat.card q.ker).Prime) :
    Function.Injective (lifted (A := A) (q := q)) := by
  rintro (_ | s) (_ | t) he
  · rfl
  · exact (none_ne_some hp t he).elim
  · exact (none_ne_some hp s he.symm).elim
  · congr 1
    apply Subtype.ext
    apply MonoidHom.ext
    intro a
    have hm : s.val a ∈ lifted (some s) := MonoidHom.mem_range.mpr ⟨a, rfl⟩
    rw [he] at hm
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp hm
    have he' : b = a := Subtype.ext ((t.property b).symm.trans
      ((congrArg q hb).trans (s.property a)))
    exact hb.symm.trans (congrArg t.val he')

private theorem lifted_surjective (hp : (Nat.card q.ker).Prime)
    (H : Subgroup G) (hm : H.map q = A) : ∃ s : Option (Sec q A), lifted s = H := by
  have im {x : G} (hx : x ∈ H) : q x ∈ A := hm ▸ Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  have pre {a : Q} (ha : a ∈ A) : ∃ x ∈ H, q x = a := by
    rw [← hm] at ha
    exact Subgroup.mem_map.mp ha
  by_cases hi : ∃ x ∈ H, x ∈ q.ker ∧ x ≠ 1
  · obtain ⟨z, hz, hzk, hzne⟩ := hi
    refine ⟨none, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyq⟩ := pre (a := q x) hx
      have hker : x * y⁻¹ ∈ q.ker :=
        MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hyq, mul_inv_cancel])
      obtain ⟨n, hn⟩ := powers hp hzk hzne hker
      have hh := H.mul_mem (H.zpow_mem hz n) hy
      rwa [hn, inv_mul_cancel_right] at hh
    · exact fun hx => im hx
  · let f : H →* A := (q.comp H.subtype).codRestrict A (fun x => im x.property)
    have bij : Function.Bijective f := by
      constructor
      · intro x y he
        have hq : q x = q y := congrArg Subtype.val he
        apply Subtype.ext
        exact mul_inv_eq_one.mp (by
          by_contra h
          exact hi ⟨x * (y : G)⁻¹, H.mul_mem x.property (H.inv_mem y.property),
            MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hq, mul_inv_cancel]), h⟩)
      · intro a
        obtain ⟨x, hx, he⟩ := pre a.property
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩
    let e := MulEquiv.ofBijective f bij
    let s : Sec q A := ⟨H.subtype.comp e.symm.toMonoidHom,
      fun a => congrArg Subtype.val (e.apply_symm_apply a)⟩
    refine ⟨some s, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
      exact (e.symm a).property
    · intro hx
      exact MonoidHom.mem_range.mpr ⟨e ⟨x, hx⟩,
        congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩

/- Whatever lifts are chosen, any element of the kernel can be absorbed between
   the two factors once their set product contains a nontrivial kernel element.
   Centrality is used exactly to commute the two factors of that witness. -/
private theorem cover_from_kernel (hp : (Nat.card q.ker).Prime) (hz : q.ker ≤ Subgroup.center G)
    {H K : Subgroup G} (hc : Covers (H.map q) (K.map q))
    {u v : G} (hu : u ∈ H) (hv : v ∈ K) (hk : u * v ∈ q.ker) (hne : u * v ≠ 1) :
    Covers H K := by
  have comm : Commute u v := by
    have hh := Subgroup.mem_center_iff.mp (hz hk) u
    rw [mul_assoc u v u] at hh
    exact mul_left_cancel hh
  intro x
  obtain ⟨a, ha, b, hb, he⟩ := hc (q x)
  obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.mp ha
  obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp hb
  have hx : r⁻¹ * x * s⁻¹ ∈ q.ker := MonoidHom.mem_ker.mpr (by
    rw [map_mul, map_mul, map_inv, map_inv, ← he, inv_mul_cancel_left, mul_inv_cancel])
  obtain ⟨n, hn⟩ := powers hp hk hne hx
  rw [comm.mul_zpow n] at hn
  refine ⟨r * u ^ n, H.mul_mem hr (H.zpow_mem hu n), v ^ n * s,
    K.mul_mem (K.zpow_mem hv n) hs, ?_⟩
  rw [mul_assoc, ← mul_assoc (u ^ n), hn, inv_mul_cancel_right, mul_inv_cancel_left]

private theorem good_covers (hs : Function.Surjective q)
    (hp : (Nat.card q.ker).Prime) (hz : q.ker ≤ Subgroup.center G)
    (hc : Covers A B) (s : Option (Sec q A)) (t : Option (Sec q B))
    (hg : Good s t) : Covers (lifted s) (lifted t) := by
  have hm : Covers ((lifted s).map q) ((lifted t).map q) := by
    rw [lifted_map hs, lifted_map hs]; exact hc
  obtain ⟨z, hk, hn⟩ := nontrivial_ker hp
  cases s with
  | none =>
    have h : z ∈ lifted (q := q) (A := A) none := Subgroup.mem_comap.mpr (by
      rw [MonoidHom.mem_ker.mp hk]; exact A.one_mem)
    exact cover_from_kernel hp hz hm h (lifted t).one_mem (by simpa) (by simpa)
  | some s =>
    cases t with
    | none =>
      have h : z ∈ lifted (q := q) (A := B) none := Subgroup.mem_comap.mpr (by
        rw [MonoidHom.mem_ker.mp hk]; exact B.one_mem)
      exact cover_from_kernel hp hz hm (lifted (some s)).one_mem h (by simpa) (by simpa)
    | some t =>
      by_contra bad
      apply hg
      apply Subtype.ext
      apply MonoidHom.ext
      intro a
      let u : A := Subgroup.inclusion inf_le_left a
      let v : B := Subgroup.inclusion inf_le_right a
      change s.val u = t.val v
      by_contra ne
      have hu : s.val u ∈ lifted (some s) := MonoidHom.mem_range.mpr ⟨u, rfl⟩
      have hv : t.val v ∈ lifted (some t) := MonoidHom.mem_range.mpr ⟨v, rfl⟩
      have he : s.val u * (t.val v)⁻¹ ∈ q.ker := MonoidHom.mem_ker.mpr (by
        rw [map_mul, map_inv, s.property, t.property]
        exact mul_inv_cancel _)
      exact bad (cover_from_kernel hp hz hm hu ((lifted (some t)).inv_mem hv)
        he (mt mul_inv_eq_one.mp ne))

private theorem covers_good (hp : (Nat.card q.ker).Prime)
    (s : Option (Sec q A)) (t : Option (Sec q B)) (hc : Covers (lifted s) (lifted t)) :
    Good s t := by
  cases s with
  | none => cases t <;> trivial
  | some s =>
    cases t with
    | none => trivial
    | some t =>
      intro he
      obtain ⟨z, hk, hn⟩ := nontrivial_ker hp
      obtain ⟨x, hx, y, hy, rfl⟩ := hc z
      obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
      obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp hy
      have hab := MonoidHom.mem_ker.mp hk
      rw [map_mul, s.property, t.property] at hab
      have hae : (a : Q) = (↑b : Q)⁻¹ := eq_inv_of_mul_eq_one_left hab
      let c : ↥(A ⊓ B) := ⟨a, a.property, by rw [hae]; exact B.inv_mem b.property⟩
      have hb : Subgroup.inclusion (inf_le_right : A ⊓ B ≤ B) c = b⁻¹ := Subtype.ext hae
      have he' := DFunLike.congr_fun (congrArg Subtype.val he) c
      change s.val a = t.val (Subgroup.inclusion inf_le_right c) at he'
      rw [hb, map_inv] at he'
      exact hn (by rw [he', inv_mul_cancel])

/-- For a central quotient of prime kernel, count lifts by independently
    choosing preimages or sections. If both choices are sections, their
    restrictions to the common subgroup must be distinct. -/
theorem fiber_equiv [Finite G] [Finite Q]
    (hs : Function.Surjective q) (hp : (Nat.card q.ker).Prime) (hz : q.ker ≤ Subgroup.center G)
    (A B : Subgroup Q) (hc : Covers A B) :
    ∃ e : Choices q A B ≃ Fiber q A B, ∀ r,
      Nat.card (e r).val.val.1 = liftSize r.val.1 ∧
      Nat.card (e r).val.val.2 = liftSize r.val.2 := by
  let f : Choices q A B → Fiber q A B := fun r =>
    ⟨⟨(lifted r.val.1, lifted r.val.2), good_covers hs hp hz hc _ _ r.property⟩,
      lifted_map hs _, lifted_map hs _⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro r s h
      apply Subtype.ext
      exact Prod.ext (lifted_injective hp (congrArg (fun b : Fiber q A B => b.val.val.1) h))
        (lifted_injective hp (congrArg (fun b : Fiber q A B => b.val.val.2) h))
    · rintro ⟨⟨⟨H, K⟩, hk⟩, hA, hB⟩
      obtain ⟨s, rfl⟩ := lifted_surjective hp H hA
      obtain ⟨t, rfl⟩ := lifted_surjective hp K hB
      exact ⟨⟨(s, t), covers_good hp s t hk⟩, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, fun r => ⟨lifted_card hs r.val.1, lifted_card hs r.val.2⟩⟩

end Factor
