module

public import DiamondProof.Masks

@[expose] public section

/-! Kernel computations for the two finite subgroup lattices.

A row stores an element and the bit sets of its lower and upper bounds.
Intersecting two columns of the same kind gives the common bounds.
A grading check lets us discard triples spanning different ranks. -/

namespace Diamonds.Count

def sub (x y : Nat) : Bool := x &&& y == x

def pack (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (pack p xs <<< 1) ||| (p x).toNat

structure Row where
  m : Nat
  dn : Nat
  up : Nat

def row (l : List Nat) (x : Nat) : Row :=
  ⟨x, pack (fun y => sub y x) l, pack (sub x) l⟩

def rows (l : List Nat) : List Row := l.map (row l)

def valid (x y z : Row) : Bool :=
  x.dn &&& y.dn == x.dn &&& z.dn &&
  x.dn &&& y.dn == y.dn &&& z.dn &&
  x.up &&& y.up == x.up &&& z.up &&
  x.up &&& y.up == y.up &&& z.up

def tight (all : List Row) (x y z : Row) : Bool :=
  let d := x.dn &&& y.dn
  let u := x.up &&& y.up
  all.all fun w =>
    !(sub d w.dn && sub u w.up) || w.dn == d || w.up == u ||
    w.m == x.m || w.m == y.m || w.m == z.m

def first (mask : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => if mask &&& c == 0 then 1 + first mask cs else 0

def rank (cells : List Nat) (x : Row) : Nat := first x.up cells

def grading (cells : List Nat) (xs : List Row) : Bool :=
  xs.all fun x => xs.all fun y =>
    rank cells x + rank cells y + first (x.dn &&& y.dn) cells.reverse ==
    6 + first (x.up &&& y.up) cells

def inner (all : List Row) (x y : Row) : List Row → List Bool
  | [] => []
  | z :: zs =>
    if valid x y z then tight all x y z :: inner all x y zs else inner all x y zs

def middle (all : List Row) (x : Row) : List Row → List Bool
  | [] => []
  | y :: ys => inner all x y ys ++ middle all x ys

def outer (all : List Row) (cells : List Nat) : List Row → List Bool
  | [] => []
  | x :: xs => middle all x (xs.filter (fun y => rank cells x == rank cells y)) ++
               outer all cells xs

def tally (xs : List Bool) : Nat × Nat := (xs.length, xs.count true)

def answer (l cells : List Nat) := tally (outer (rows l) cells (rows l))

def cellsA : List Nat := [
  1,
  9535514,
  20774297961337015450726560726128484,
  2783750816454992986512454452131670144,
  103518137657646592842536112586955440128,
  233959704148875540618875313831945437184,
  340282366920938463463374607431768211456]

def cellsB : List Nat := [
  1,
  649354019968127996343035032246322,
  2723794657941643384351699085715782000836,
  11424422830105344979122818265916131637727429384,
  27016721943142038105058555316650600454083846472704,
  347116272788015208302809975687972241017446342852608,
  374144419156711147060143317175368453031918731001856]

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem gradeA : grading cellsA (rows masksA) = true := by decide +kernel
theorem gradeB : grading cellsB (rows masksB) = true := by decide +kernel

theorem answerA : answer masksA cellsA = (861, 189) := by decide +kernel
theorem answerB : answer masksB cellsB = (2177, 497) := by decide +kernel

end Diamonds.Count
