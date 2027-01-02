module

public import Mathlib

@[expose] public section
open Subgroup

namespace CD

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]


def Roots (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ a b : G, a ^ p = 1 → b ^ p = 1 → b ≠ 1 → a ∈ zpowers b

lemma pgen {a : G} (ha : a ^ p = 1) (hne : a ≠ 1) :
    orderOf a = p := by
  exact ((Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one ha)).resolve_left
    (by simpa [orderOf_eq_one_iff] using hne)

omit hp in
lemma aligned (h : Roots G p) {y t : G} (hy : (y ^ p) ^ p = 1)
    (ht : (t ^ p) ^ p = 1) (hnt : t ^ p ≠ 1) (hc : Commute t y) :
    y ∈ zpowers t := by
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (h _ _ hy ht hnt)
  have he : (y * (t ^ i)⁻¹) ^ p = 1 := by
    rw [((hc.zpow_left i).inv_left.symm).mul_pow, inv_pow]
    have e : (t ^ i) ^ p = y ^ p := by
      rw [← hi, ← zpow_natCast, ← zpow_natCast t p, ← zpow_mul, mul_comm i, zpow_mul]
    rw [e, mul_inv_cancel]
  have hm := zpowers_le_of_mem ((zpowers t).pow_mem (mem_zpowers t) p) (h _ _ he ht hnt)
  exact ((zpowers t).mul_mem_cancel_right
    ((zpowers t).inv_mem ((zpowers t).zpow_mem (mem_zpowers t) i))).mp hm

omit hp in
lemma contains (h : Roots G p) (pg : IsPGroup p G) {y t : G}
    (hy : (y ^ p) ^ p = 1) (hnt : t ^ p ≠ 1) (hc : Commute t y) :
    y ∈ zpowers t := by
  obtain ⟨n,hn⟩ := pg t
  induction n generalizing t with
  | zero =>
    simp only [pow_zero, pow_one] at hn
    exact (hnt (by rw [hn, one_pow])).elim
  | succ n ih =>
    rw [pow_succ, mul_comm, pow_mul] at hn
    by_cases e : (t ^ p) ^ p = 1
    · exact aligned h hy e hnt hc
    · exact zpowers_le_of_mem ((zpowers t).pow_mem (mem_zpowers t) p)
        (ih e (hc.pow_left p) hn)

lemma central_prime [Finite G] [Nontrivial G] (pg : IsPGroup p G) :
    ∃ z : G, z ∈ center G ∧ orderOf z = p := by
  have := pg.center_nontrivial
  have hd := ((pg.to_subgroup (center G)).card_eq_or_dvd).resolve_left
    (fun he => (center G).nontrivial_iff_ne_bot.mp this (card_eq_one.mp he))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  exact ⟨z,z.property,(Subgroup.orderOf_coe z).trans hz⟩

lemma card_image {T : Type*} [Group T] (f : G →* T) (H : Subgroup G) :
    Nat.card H = Nat.card (H ⊓ f.ker : Subgroup G) * Nat.card (H.map f) := by
  let k := f.comp H.subtype
  have hk : k.ker = (H ⊓ f.ker : Subgroup G).subgroupOf H := by
    ext x
    change f x.val = 1 ↔ x.val ∈ H ∧ f x.val = 1
    simp [x.property]
  have hr : k.range = H.map f := by
    ext x
    exact ⟨fun ⟨a,e⟩ => ⟨a,a.property,e⟩,fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,e⟩⟩
  have e := k.ker.card_mul_index.symm
  rw [index_ker, hk, hr, Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv] at e
  exact e

lemma card_preimage {T : Type*} [Group T] {f : G →* T} (hf : Function.Surjective f)
    (H : Subgroup T) :
    Nat.card (H.comap f) = Nat.card f.ker * Nat.card H := by
  rw [card_image f, map_comap_eq_self_of_surjective hf, inf_eq_right.mpr]
  intro x hx
  change f x ∈ H
  rw [MonoidHom.mem_ker.mp hx]
  exact H.one_mem

end CD
