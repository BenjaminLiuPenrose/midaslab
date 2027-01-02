module

public import MeasureProof.Measure

@[expose] public section
open Subgroup

namespace CD

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]


variable {Q : Type*} [Group Q]

lemma commute_of_cyclic {f : G →* Q} (hk : f.ker ≤ center G)
    (hf : Function.Surjective f) {a b : G} {x : Q}
    (ha : f a ∈ zpowers x) (hb : f b ∈ zpowers x) : Commute a b := by
  obtain ⟨c,rfl⟩ := hf x
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp ha
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp hb
  have u : a * (c^i)⁻¹ ∈ center G := hk (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hi,mul_inv_cancel])
  have v : b * (c^j)⁻¹ ∈ center G := hk (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hj,mul_inv_cancel])
  have e : Commute (c^i) (b * (c^j)⁻¹) := mem_center_iff.mp v _
  have d := e.mul_right (((Commute.refl c).zpow_left i).zpow_right j)
  rw [inv_mul_cancel_right] at d
  have l : Commute b (a * (c^i)⁻¹) := mem_center_iff.mp u _
  have r := l.mul_right d.symm
  rw [inv_mul_cancel_right] at r
  exact r.symm

variable {B : Subgroup G}
local notation "C" => centralizer (B : Set G)

def up (f : C →* Q) (L : Subgroup Q) : Subgroup G :=
  (L.comap f).map (C).subtype

lemma mem_up (f : C →* Q) (L : Subgroup Q) (t : C) :
    t.val ∈ up f L ↔ f t ∈ L := by
  constructor
  · rintro ⟨a,ha,e⟩
    have : a = t := Subtype.ext e
    exact this ▸ (show f a ∈ L from ha)
  · exact fun h => ⟨t,h,rfl⟩

lemma card_up {f : C →* Q} (hf : Function.Surjective f)
    (hk : f.ker = B.subgroupOf C) (hb : B ≤ C) (L : Subgroup Q) :
    Nat.card (up f L) = Nat.card B * Nat.card L := by
  rw [up,card_map_of_injective (C).subtype_injective,card_preimage hf,hk,
    Nat.card_congr (subgroupOfEquivOfLe hb).toEquiv]

lemma up_le {f : C →* Q} (hk : f.ker = B.subgroupOf C)
    (hb : B ≤ C) (L : Subgroup Q) : B ≤ up f L := by
  intro x hx
  let a : C := ⟨x,hb hx⟩
  have he : a ∈ f.ker := by rw [hk]; exact hx
  exact (mem_up f L a).mpr (by rw [MonoidHom.mem_ker.mp he]; exact L.one_mem)

lemma ker_central : B.subgroupOf C ≤ center C := by
  intro x hx
  exact mem_center_iff.mpr fun y =>
    Subtype.ext (mem_centralizer_iff.mp y.property _ hx).symm

lemma up_ab {f : C →* Q} (hf : Function.Surjective f)
    (hk : f.ker = B.subgroupOf C) (x : Q) :
    up f (zpowers x) ≤ centralizer (up f (zpowers x) : Set G) := by
  rintro a ⟨b,hb,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro t ⟨c,hc,rfl⟩
  exact congrArg Subtype.val (commute_of_cyclic (hk.le.trans ker_central) hf
    (x := x) (a := c) (b := b) hc hb).eq

lemma up_cen {f : C →* Q} (hf : Function.Surjective f)
    (hk : f.ker = B.subgroupOf C) (hb : B ≤ C) (x : Q) :
    centralizer (up f (zpowers x) : Set G) ≤ up f (centralizer ({x} : Set Q)) := by
  intro t ht
  let a : C := ⟨t,centralizer_le (up_le hk hb _) ht⟩
  apply (mem_up f _ a).mpr
  rw [mem_centralizer_singleton_iff]
  obtain ⟨b,rfl⟩ := hf x
  have hc : Commute a b := by
    exact Subtype.ext (mem_centralizer_iff.mp ht b.val
      ((mem_up f _ b).mpr (mem_zpowers _))).symm
  exact hc.map f

end CD
