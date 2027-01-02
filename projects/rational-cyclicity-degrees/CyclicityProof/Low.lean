module
public import CyclicityProof.High
open SemidirectProduct Subgroup ArithmeticFunction
namespace CycReal

variable {A B : Type*} [CommGroup A] [Group B] [Finite A] [Finite B]
  [IsCyclic A] [IsCyclic B] {f : B →* MulAut A} {g : B}

private theorem split_nums {G : Type*} [Group G] [Finite G] (P : Subgroup G → Prop)
    (L : Subgroup G) (iffL : ∀ H, ¬ P H ↔ H ≤ L) (lc : IsCyclic L) :
    Nat.card (Subgroup G) = Nat.card (Subgroup L) + Nat.card {H // P H} ∧
    cyc G = Nat.card (Subgroup L) + Nat.card {H // P H ∧ IsCyclic H} := by
  classical
  have low : Nat.card {H // ¬ P H} = Nat.card (Subgroup L) := by
    symm
    apply Nat.card_congr
    let F : Subgroup L → {H // ¬ P H} :=
      fun U => ⟨U.map L.subtype,(iffL _).mpr (by rintro _ ⟨x,_,rfl⟩; exact x.property)⟩
    apply Equiv.ofBijective F
    constructor
    · exact fun U V h => map_injective L.subtype_injective (congrArg Subtype.val h)
    · rintro ⟨H,h⟩
      exact ⟨H.comap L.subtype,Subtype.ext (map_comap_eq_self (by rw [range_subtype]; exact (iffL H).mp h))⟩
  constructor
  · rw [← Nat.card_congr (Equiv.sumCompl P),Nat.card_sum, low,add_comm]
  · let Q (U : Subgroup G) := IsCyclic U
    have e : {H // ¬ P H} ≃ {H : {U // Q U} // ¬ P H.val} :=
      ⟨fun H => ⟨⟨H.val, isCyclic_of_le ((iffL _).mp H.property)⟩,H.property⟩,
       fun H => ⟨H.val.val,H.property⟩,fun _ => rfl,fun _ => rfl⟩
    let t : {H : {U // Q U} // P H.val} ≃ {H // P H ∧ IsCyclic H} :=
      ⟨fun H => ⟨H.val.val,H.property,H.val.property⟩,
       fun H => ⟨⟨H.val,H.property.2⟩,H.property.1⟩,fun _ => rfl,fun _ => rfl⟩
    change Nat.card {U // Q U} = _
    rw [← Nat.card_congr (Equiv.sumCompl (fun H : {U // Q U} => P H.val)),
      Nat.card_sum, Nat.card_congr t, ← Nat.card_congr e,low,add_comm]

public theorem semi_counts {p k : ℕ} (hp : p.Prime) (cb : Nat.card B = p^(k+1))
    (co : (Nat.card A).Coprime p) (gen : zpowers g = ⊤)
    (ord : orderOf (f g) = p) (free : ∀ a : A, f g a = a → a = 1) :
    Nat.card (Subgroup (A ⋊[f] B)) = (k+1)*sigma 0 (Nat.card A)+sigma 1 (Nat.card A) ∧
    cyc (A ⋊[f] B) = (k+1)*sigma 0 (Nat.card A)+Nat.card A := by
  have : Finite (A ⋊[f] B) := Finite.of_equiv (A × B) equivProd.symm
  have fr : f.range = zpowers (f g) := by
    apply le_antisymm
    · rintro _ ⟨b,rfl⟩
      obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (show b ∈ zpowers g by rw [gen]; trivial)
      rw [← hi,map_zpow]
      exact mem_zpowers_iff.mpr ⟨i,rfl⟩
    · exact zpowers_le.mpr ⟨g,rfl⟩
  have idx : f.ker.index = p := by rw [index_ker,fr,Nat.card_zpowers,ord]
  have ck : Nat.card f.ker = p^k := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    conv_lhs => rw [← idx,card_mul_index]
    rw [cb,pow_succ]
  let L : Subgroup (A ⋊[f] B) := f.ker.comap rightHom
  have iffL (H : Subgroup (A ⋊[f] B)) : ¬ High f g H ↔ H ≤ L := by
    constructor
    · intro hn
      let J := H.map rightHom
      have j : J ≠ ⊤ := by
        intro e
        obtain ⟨z,hz,ez⟩ := (show g ∈ J by rw [e]; trivial)
        apply hn
        refine ⟨z.left,?_⟩
        change z.right = g at ez
        rwa [← ez]
      have d := J.index_dvd_card
      rw [cb] at d
      obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp d
      have le : J ≤ f.ker := by
        rw [IsCyclic.subgroup_le_iff_index_dvd,idx,hi]
        apply dvd_pow_self
        rintro rfl
        exact j (index_eq_one.mp (by simpa using hi))
      exact fun z hz => le ⟨z,hz,rfl⟩
    · rintro le ⟨x,hx⟩
      have h : f g = 1 := le hx
      rw [h,orderOf_one] at ord
      exact hp.ne_one ord.symm
  let e : L ≃* A × f.ker :=
    { toFun := fun z => (z.val.left,⟨z.val.right,z.property⟩)
      invFun := fun z => ⟨⟨z.1,z.2.val⟩,z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := by
        intro x y
        apply Prod.ext
        · change x.val.left * f x.val.right y.val.left = x.val.left * y.val.left
          rw [show f x.val.right = 1 from x.property]; rfl
        · rfl }
  have lc : IsCyclic L := e.isCyclic.mpr (Group.isCyclic_prod_iff.mpr
    ⟨inferInstance,inferInstance,by rw [ck]; exact co.pow_right k⟩)
  have nl : Nat.card (Subgroup L) = (k+1)*sigma 0 (Nat.card A) := by
    rw [num_subgroups, Nat.card_congr e.toEquiv,Nat.card_prod,ck,
      isMultiplicative_sigma.map_mul_of_coprime (co.pow_right k),sigma_apply_prime_pow hp]
    simp [mul_comm]
  obtain ⟨n,c⟩ := split_nums (High f g) L iffL lc
  obtain ⟨u,v⟩ := high_counts gen free
  rw [nl,u] at n
  rw [nl,v] at c
  exact ⟨n,c⟩

end CycReal
