module
public import ExponentProof.Defs
public import ExponentProof.Links

@[expose] public section
namespace ExpClasses
open Subgroup Monoid

variable {G : Type*} [Group G] {a b : ℕ}

theorem Full.partialOrder (f : Full G) : Partial G :=
  ⟨fun h => h.refl, fun h g => h.antisymm g,
    fun h g => f h.left g.right (h.dvd.trans g.dvd)⟩

variable [Finite G]

theorem Meets.gcd (m : Meets G) (ha : Value G a) (hb : Value G b) :
    Link G (Nat.gcd a b) a ∧ Link G (Nat.gcd a b) b := by
  obtain ⟨d,da,db,h⟩ := m ha hb
  have hd : d = Nat.gcd a b := by
    apply Nat.dvd_antisymm (Nat.dvd_gcd da.dvd db.dvd)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hl
    exact (h (prime_link ha hp (hl.trans (Nat.gcd_dvd_left _ _)))
      (prime_link hb hp (hl.trans (Nat.gcd_dvd_right _ _)))).dvd
  rw [← hd]
  exact ⟨da,db⟩

theorem Meets.criteria (m : Meets G) : Full G ∧ Closed G := by
  constructor
  · intro a b ha hb hl
    have ht := (m.gcd ha hb).2
    rwa [Nat.gcd_eq_left hl] at ht
  · exact fun ha hb => (m.gcd ha hb).1.left

omit [Finite G] in
theorem meet_of (f : Full G) (cl : Closed G) : Meets G := by
  intro a b ha hb
  have hg := cl ha hb
  exact ⟨_,f hg ha (Nat.gcd_dvd_left _ _), f hg hb (Nat.gcd_dvd_right _ _),
    fun ca cb => f ca.left hg (Nat.dvd_gcd ca.dvd cb.dvd)⟩

theorem join_of (f : Full G) (cl : Closed G) : Joins G := by
  classical
  intro a b ha hb
  have hu : ∃ d, Value G d ∧ a ∣ d ∧ b ∣ d := by
    obtain ⟨A,rfl⟩ := ha
    obtain ⟨B,rfl⟩ := hb
    exact ⟨_,⟨⊤,rfl⟩,exponent_dvd_of_monoidHom (inclusion le_top)
      (inclusion_injective _),exponent_dvd_of_monoidHom (inclusion le_top)
      (inclusion_injective _)⟩
  obtain ⟨hd,ad,bd⟩ := Nat.find_spec hu
  refine ⟨Nat.find hu, f ha hd ad, f hb hd bd, ?_⟩
  intro c ac bc
  have gc := cl hd ac.right
  have le := Nat.find_min' hu ⟨gc,Nat.dvd_gcd ad ac.dvd,Nat.dvd_gcd bd bc.dvd⟩
  have e := le_antisymm le (Nat.gcd_le_left c hd.pos)
  exact f hd ac.right (e.symm ▸ Nat.gcd_dvd_right (Nat.find hu) c)

theorem lattice_iff (G : Type*) [Group G] [Finite G] :
    IsLattice G ↔ Full G ∧ Closed G := by
  refine ⟨fun h => Meets.criteria h.2.1, ?_⟩
  rintro ⟨f,cl⟩
  exact ⟨f.partialOrder,meet_of f cl,join_of f cl⟩

theorem meets_iff (G : Type*) [Group G] [Finite G] :
    Meets G ↔ IsLattice G := ⟨fun m => (lattice_iff G).mpr m.criteria,fun h => h.2.1⟩

end ExpClasses
