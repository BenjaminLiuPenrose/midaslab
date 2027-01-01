module

public import GapProof.Base

@[expose] public section

/-!
# Reduction to a Sylow subgroup

Two elementary uses of the fact that the Sylow subgroups generate a finite group.
The first moves a failure of permutability into one Sylow subgroup in the first
coordinate. The second promotes invariance under this Sylow subgroup to
normality in a finite nilpotent group.
-/

namespace Gap

open scoped Pointwise

/-- The subgroup of elements satisfying the predicate in both directions
contains every Sylow subgroup. Thus no prime divides its index. -/
private theorem fromSylows {G : Type} [Group G] [Finite G] (R : G → Prop)
    (one : R 1) (mul : ∀ a b, R a → R b → R (a*b))
    (all : ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, ∀ x ∈ (P : Subgroup G), R x) :
    ∀ g : G, R g := by
  let L : Subgroup G :=
    { carrier := {g | R g ∧ R g⁻¹}
      one_mem' := ⟨one, by simpa using one⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨mul _ _ ha.1 hb.1, by rw [mul_inv_rev]; exact mul _ _ hb.2 ha.2⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have top : L = ⊤ := by
    apply Subgroup.index_eq_one.mp
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    let : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := Classical.arbitrary _
    have le : (P : Subgroup G) ≤ L :=
      fun x hx => ⟨all p hp P x hx, all p hp P _ ((P : Subgroup G).inv_mem hx)⟩
    exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le le))
  intro g
  have hg : g ∈ L := by rw [top]; trivial
  exact hg.1

/-- In one coordinate, localization to a Sylow subgroup preserves some failure. -/
theorem localize {G : Type} [Group G] [Finite G]
    (H K : Subgroup G) (h : ¬ Perm H K) :
    ∃ (p : ℕ) (_ : p.Prime) (X : Subgroup G), IsPGroup p X ∧ X ≤ H ∧ ¬ Perm X K := by
  by_contra absent
  let R (x : H) := ∀ y ∈ K, (x : G)*y ∈ (K : Set G)*(H : Set G)
  have one : R 1 := by
    intro y hy
    exact Set.mem_mul.mpr ⟨y,hy,1,H.one_mem,by simp⟩
  have mul : ∀ a b, R a → R b → R (a*b) := by
    intro a b ha hb y hy
    obtain ⟨t,ht,u,hu,he⟩ := Set.mem_mul.mp (hb y hy)
    obtain ⟨r,hr,s,hs,hf⟩ := Set.mem_mul.mp (ha t ht)
    refine Set.mem_mul.mpr ⟨r,hr,s*u,H.mul_mem hs hu,?_⟩
    rw [← mul_assoc,hf,Subgroup.coe_mul,mul_assoc,mul_assoc,he]
  have all : ∀ p : ℕ, p.Prime → ∀ P : Sylow p H, ∀ x ∈ (P : Subgroup H), R x := by
    intro p hp S x hx y hy
    let : Fact p.Prime := ⟨hp⟩
    let X := (S : Subgroup H).map H.subtype
    have perm : (X : Set G)*(K : Set G) = (K : Set G)*(X : Set G) := by
      by_contra bad
      exact absent ⟨p,hp,X,S.isPGroup.map H.subtype,Subgroup.map_subtype_le _,bad⟩
    have t : (x : G)*y ∈ (X : Set G)*(K : Set G) :=
      Set.mem_mul.mpr ⟨x, Subgroup.mem_map.mpr ⟨x,hx,rfl⟩, y,hy,rfl⟩
    rw [perm] at t
    exact Set.mul_subset_mul (Set.Subset.refl _) (Subgroup.map_subtype_le _) t
  have good := fromSylows R one mul all
  apply h
  unfold Perm
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hg
    exact good ⟨x,hx⟩ y hy
  · intro g hg
    obtain ⟨y,hy,x,hx,rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨a,ha,b,hb,he⟩ := Set.mem_mul.mp (good ⟨x⁻¹,H.inv_mem hx⟩ y⁻¹ (K.inv_mem hy))
    refine Set.mem_mul.mpr ⟨b⁻¹,H.inv_mem hb,a⁻¹,K.inv_mem ha,?_⟩
    change a*b = x⁻¹*y⁻¹ at he
    rw [← mul_inv_rev,he,mul_inv_rev,inv_inv,inv_inv]

/-- Subgroups normal in a Sylow subgroup are normal in the full finite nilpotent group. -/
theorem fixed_normal {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (X : Subgroup G)
    (hX : X ≤ (P : Subgroup G))
    (h : ∀ g : (P : Subgroup G), ∀ x ∈ X, (g:G)*x*(g:G)⁻¹ ∈ X) : X.Normal := by
  let R (g : G) := ∀ x ∈ X, g*x*g⁻¹ ∈ X
  have one : R 1 := by
    intro x hx
    simpa using hx
  have mul : ∀ a b, R a → R b → R (a*b) := by
    intro a b ha hb x hx
    simpa only [mul_inv_rev,mul_assoc] using ha _ (hb x hx)
  have all : ∀ q : ℕ, q.Prime → ∀ Q : Sylow q G, ∀ g ∈ (Q : Subgroup G), R g := by
    intro q hq Q g hg x hx
    let : Fact q.Prime := ⟨hq⟩
    by_cases same : q = p
    · subst q
      exact h ⟨g,Q.isPGroup.le_sylow_of_normal P hg⟩ x hx
    have co : (orderOf g).Coprime (orderOf x) := by
      obtain ⟨m,hm⟩ := Q.isPGroup.exists_orderOf_eq_pow ⟨g,hg⟩
      obtain ⟨n,hn⟩ := P.isPGroup.exists_orderOf_eq_pow ⟨x,hX hx⟩
      rw [Subgroup.orderOf_mk] at hm hn
      rw [hm,hn]
      exact (((Nat.coprime_primes hq Fact.out).mpr same).pow_left _).pow_right _
    rw [(Group.IsNilpotent.commute_of_orderOf_coprime co).eq,mul_inv_cancel_right]
    exact hx
  exact ⟨fun x hx g => fromSylows R one mul all g x hx⟩


theorem local_pair {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (A B : Subgroup G) (ca : IsCyclic A) (cb : IsCyclic B) (h : ¬ Perm A B) :
    ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G) (X Y : Subgroup G),
    X ≤ (P:Subgroup G) ∧ Y ≤ (P:Subgroup G) ∧ IsCyclic X ∧ IsCyclic Y ∧ ¬ Perm X Y := by
  obtain ⟨p,hp,X,hx,hXA,bx⟩ := localize A B h
  obtain ⟨q,hq,Y,hy,hYB,by'⟩ := localize B X (fun e => bx (Eq.symm e))
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨P,hP⟩ := hx.exists_le_sylow
  by_cases eq : q = p
  · subst q
    have xcy : IsCyclic X := (Subgroup.subgroupOfEquivOfLe hXA).isCyclic.mp inferInstance
    have ycy : IsCyclic Y := (Subgroup.subgroupOfEquivOfLe hYB).isCyclic.mp inferInstance
    obtain ⟨Q,hQ⟩ := hy.exists_le_sylow
    exact ⟨p,hp,P,X,Y,hP,hQ.trans (Q.isPGroup.le_sylow_of_normal P),xcy,ycy,fun e => by' (Eq.symm e)⟩
  · have cm (y : G) (hy' : y ∈ Y) (x : G) (hx' : x ∈ X) : y*x=x*y := by
      obtain ⟨i,hi⟩ := hy.exists_orderOf_eq_pow ⟨y,hy'⟩
      obtain ⟨j,hj⟩ := hx.exists_orderOf_eq_pow ⟨x,hx'⟩
      rw [Subgroup.orderOf_mk] at hi hj
      apply Group.IsNilpotent.commute_of_orderOf_coprime
      rw [hi,hj]
      exact (((Nat.coprime_primes hq hp).mpr eq).pow_left _).pow_right _
    apply False.elim
    apply by'
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy',x,hx',rfl⟩
      exact ⟨x,hx',y,hy',(cm _ hy' _ hx').symm⟩
    · rintro _ ⟨x,hx',y,hy',rfl⟩
      exact ⟨y,hy',x,hx',cm _ hy' _ hx'⟩

end Gap
