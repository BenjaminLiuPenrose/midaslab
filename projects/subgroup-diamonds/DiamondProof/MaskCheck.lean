module

public import DiamondProof.Masks

@[expose] public section

namespace Diamonds.Cert

def addA (i j : Nat) : Nat :=
  (i % 4 + j % 4) % 4 + 4 * ((i / 4 % 4 + j / 4 % 4) % 4) +
  16 * ((i / 16 + j / 16) % 4)
def addB (i j : Nat) : Nat :=
  (i % 8 + j % 8) % 8 + 8 * ((i / 8 % 2 + j / 8 % 2) % 2) +
  16 * ((i / 16 % 2 + j / 16 % 2) % 2) + 32 * ((i / 32 + j / 32) % 2)

def bits (m : Nat) : List Nat := (List.range 64).filter m.testBit
def carry (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | j :: js => 2 ^ f j ||| carry f js

def check (add : Nat → Nat → Nat) (table : List Nat) : Bool :=
  table.contains 1 && table.all fun m =>
    decide (m < 2 ^ 64) && m.testBit 0 &&
    (List.range 64).all fun i =>
      if m.testBit i then
        (bits m).all (fun j => m.testBit (add i j))
      else if m.testBit (add i i) then
        table.contains (m ||| carry (add i) (bits m))
      else true

set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem checkA : check addA masksA = true := by decide +kernel
theorem checkB : check addB masksB = true := by decide +kernel
end Diamonds.Cert
