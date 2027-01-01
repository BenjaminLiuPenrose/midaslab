module
public import LexProof.Base

@[expose] public section
namespace LexCount
open Diamonds
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem a_check :
    masksA.Nodup ∧ full ∈ masksA ∧ (∀ x ∈ masksA, x &&& full = x) ∧ result masksA = 4387 := by
  decide +kernel

theorem b_check :
    masksB.Nodup ∧ full ∈ masksB ∧ (∀ x ∈ masksB, x &&& full = x) ∧ result masksB = 7371 := by
  decide +kernel
end LexCount
