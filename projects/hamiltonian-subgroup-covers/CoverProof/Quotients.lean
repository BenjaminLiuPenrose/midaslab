module
public import CoverProof.Pull

@[expose] public section
namespace SubCovers
noncomputable section
open scoped Classical
open Finset
variable {G : Type*} [Group G] [Finite G]


variable {Q : Type*} [Group Q] [Finite Q]

def exactCount (Q : Type*) [Group Q] [Finite Q] (b : Prop) (r j : ℕ) :=
  ((covers (low r (pool Q b)) j).filter fun s => joint s = ⊥).card

theorem kernel_count (f : G →* Q) (hf : Function.Surjective f) (b : Prop) (r j : ℕ) :
    ((covers (low r (pool G b)) j).filter fun s => joint s = f.ker).card =
      exactCount Q (b ∨ f.ker ≠ ⊥) r j := by
  symm
  apply card_bij' (fun s _ => pull f s) (fun s _ => s.image (Subgroup.map f))
  · intro s hs
    rw [mem_filter,pull_joint_iff f hf,pull_iff f hf]
    exact mem_filter.mp hs
  · intro s hs
    rw [mem_filter,← pull_joint_iff f hf,← pull_iff f hf,pull_push f s (mem_filter.mp hs).2]
    exact mem_filter.mp hs
  · exact fun _ _ => push_pull f hf _
  · exact fun s hs => pull_push _ _ (mem_filter.mp hs).2

def bounded (G : Type*) [Group G] [Finite G] (n : ℕ) :=
  (allSubs G).filter fun H => H.index ≤ n

@[simp] theorem mem_bounded {n : ℕ} {H : Subgroup G} :
    H ∈ bounded G n ↔ H.index ≤ n := by simp [bounded]

theorem by_joint (b : Prop) (r j : ℕ) :
    (covers (low r (pool G b)) j).card =
      ∑ N ∈ bounded G (r.factorial^j),
        ((covers (low r (pool G b)) j).filter fun s => joint s = N).card := by
  have h : ∀ s ∈ covers (low r (pool G b)) j, joint s ∈ bounded G (r.factorial^j) :=
    fun _ hs => mem_bounded.mpr (joint_bound hs)
  simpa using partition _ _ joint h (fun _ => 1)

theorem by_quotient (hn : ∀ H : Subgroup G, H.Normal) (b : Prop) (r j : ℕ) :
    (covers (low r (pool G b)) j).card =
      ∑ N ∈ bounded G (r.factorial^j), exactCount (G ⧸ N) (b ∨ N ≠ ⊥) r j := by
  rw [by_joint]
  refine sum_congr rfl fun N _ => ?_
  have := hn N
  simpa only [QuotientGroup.ker_mk'] using
    kernel_count (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) b r j

def number (G : Type*) [Group G] [Finite G] (b : Prop) (r : ℕ) :=
  (covers (pool G b) r).card

theorem quotient_formula (hn : ∀ H : Subgroup G, H.Normal) (b : Prop) (r : ℕ) :
    number G b r = ∑ j ∈ range (r+1),
      (∑ N ∈ bounded G (r.factorial^j), exactCount (G ⧸ N) (b ∨ N ≠ ⊥) r j) *
        ((pool G b).card - (low r (pool G b)).card).choose (r-j) := by
  rw [number,split_size]
  exact sum_congr rfl fun j _ => by rw [by_quotient hn]

end
end SubCovers
