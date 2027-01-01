module

public import CsdProof.LayerMaps
public import CsdProof.Counts

@[expose] public section

/-!
# Subgroup counts in the family of abelian factors

An active subgroup contains an element with odd first coordinate. Reduction
from level n+1 to n preserves these subgroups bijectively, even if we require
cyclicity. Inactive subgroups at level n+1 correspond to all subgroups at
level n. Thus the counts at all levels follow from one finite census.
-/

namespace Csd.Family

namespace Layer

variable {n : ℕ}

theorem active_down (B : Subgroup (V (n+1))) :
    active (B.map (down n)) ↔ active B := by
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, ho⟩
    exact ⟨x,hx,(odd_down x).mp ho⟩
  · rintro ⟨x,hx,ho⟩
    exact ⟨down n x, ⟨x,hx,rfl⟩, (odd_down x).mpr ho⟩

def activeEquiv (n : ℕ) :
    {B : Subgroup (V (n+1)) // active B} ≃ {B : Subgroup (V n) // active B} where
  toFun B := ⟨B.val.map (down n), (active_down _).mpr B.property⟩
  invFun B := ⟨B.val.comap (down n), by
    rw [← active_down, Subgroup.map_comap_eq_self_of_surjective (down_surj n)]
    exact B.property⟩
  left_inv B := Subtype.ext (Subgroup.comap_map_eq_self (kernel_inside B.property))
  right_inv B := Subtype.ext (Subgroup.map_comap_eq_self_of_surjective (down_surj n) B.val)

def inactiveEquiv (n : ℕ) :
    Subgroup (V n) ≃ {B : Subgroup (V (n+1)) // ¬active B} where
  toFun B := ⟨B.map (up n), by
    rintro ⟨y, ⟨x,_,he⟩,ho⟩
    exact (range_up y).mp ⟨x,he⟩ ho⟩
  invFun B := B.val.comap (up n)
  left_inv B := Subgroup.comap_map_eq_self_of_injective (up_inj n) B
  right_inv B := by
    apply Subtype.ext
    apply Subgroup.map_comap_eq_self
    intro y hy
    exact (range_up y).mpr (fun ho => B.property ⟨y,hy,ho⟩)

/-- If a subgroup is determined by its image, then a generator of the
image lifts to a generator of the subgroup. -/
theorem cyclic_map_iff {X Y : Type} [Group X] [Group Y] (f : X →* Y) (B : Subgroup X)
    (unique : ∀ H : Subgroup X, H.map f = B.map f → H = B) :
    IsCyclic B ↔ IsCyclic (B.map f) := by
  rw [Subgroup.isCyclic_iff_exists_zpowers_eq, Subgroup.isCyclic_iff_exists_zpowers_eq]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨f x, (f.map_zpowers x).symm⟩
  · rintro ⟨y,hy⟩
    have hmem : y ∈ B.map f := hy ▸ Subgroup.mem_zpowers y
    obtain ⟨x,_,rfl⟩ := Subgroup.mem_map.mp hmem
    exact ⟨x, unique _ ((f.map_zpowers x).trans hy)⟩

theorem active_cyclic (B : Subgroup (V (n+1))) (hB : active B) :
    IsCyclic B ↔ IsCyclic (B.map (down n)) := by
  apply cyclic_map_iff
  intro H h
  have hH : active H := by rw [← active_down, h, active_down]; exact hB
  exact Subgroup.map_injective_of_ker_le _ (kernel_inside hH) (kernel_inside hB) h

theorem active_cyclic_card (n : ℕ) :
    Nat.card {B : Subgroup (V (n+1)) // active B ∧ IsCyclic B} =
    Nat.card {B : Subgroup (V n) // active B ∧ IsCyclic B} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter active
      (fun B : Subgroup (V (n+1)) => IsCyclic B)),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter active
      (fun B : Subgroup (V n) => IsCyclic B))]
  exact Nat.card_congr (Equiv.subtypeEquiv (activeEquiv n)
    (fun B => active_cyclic B.val B.property))

theorem inactive_cyclic_card (n : ℕ) :
    Nat.card {B : Subgroup (V (n+1)) // ¬active B ∧ IsCyclic B} =
    Nat.card {B : Subgroup (V n) // IsCyclic B} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun B => ¬ active B)
      (fun B : Subgroup (V (n+1)) => IsCyclic B))]
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (inactiveEquiv n)
  intro B
  exact cyclic_map_iff (up n) B (fun _ h => Subgroup.map_injective (up_inj n) h)

theorem sum_card {X : Type} [Finite X] (p : X → Prop) :
    Nat.card X = Nat.card {x // p x} + Nat.card {x // ¬ p x} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p).symm

theorem card_step (n : ℕ) :
    Nat.card (Subgroup (V (n+1))) =
    Nat.card {B : Subgroup (V n) // active B} + Nat.card (Subgroup (V n)) := by
  rw [sum_card (active (n := n+1)), Nat.card_congr (activeEquiv n),
    Nat.card_congr (inactiveEquiv n).symm]

theorem cyclic_step (n : ℕ) :
    Nat.card {B : Subgroup (V (n+1)) // IsCyclic B} =
    Nat.card {B : Subgroup (V n) // active B ∧ IsCyclic B} +
    Nat.card {B : Subgroup (V n) // IsCyclic B} := by
  let p := fun B : Subgroup (V (n+1)) => IsCyclic B
  rw [sum_card (fun B : {H // p H} => active B.val),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p active),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun B => ¬active B)),
    Nat.card_congr (Equiv.subtypeEquivRight (fun B : Subgroup (V (n+1)) =>
      and_comm (a := p B) (b := active B))),
    Nat.card_congr (Equiv.subtypeEquivRight (fun B : Subgroup (V (n+1)) =>
      and_comm (a := p B) (b := ¬active B))),
    active_cyclic_card, inactive_cyclic_card]

end Layer

open Layer in
theorem counts (n : ℕ) :
    Nat.card (Subgroup (V n)) = 27*(n+2) ∧
    Nat.card {B : Subgroup (V n) // active B} = 27 ∧
    Nat.card {B : Subgroup (V n) // IsCyclic B} = 8*(n+2)+4 ∧
    Nat.card {B : Subgroup (V n) // active B ∧ IsCyclic B} = 8 := by
  induction n with
  | zero => exact Csd.counts
  | succ n ih =>
    rw [card_step, Nat.card_congr (activeEquiv n), cyclic_step, active_cyclic_card,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    omega

end Csd.Family
