import Rule30.GridLogicBound

/-!
For each binary truth table, the program consists of 29 literal
bits. The two new input digits follow it directly. The checks use
the two low variable input bits of the original Peres packet.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Plan.Packed (ones ones_bit)
open Rotor.Front.Pair.Compass.Four (stripe)

abbrev Binary := Fin 16
def key (k : Binary) : Key := ⟨k.val,by omega⟩
def pairInput (s : Batch) : Input := ⟨s.val,by omega⟩
def binary (k : Binary) (s : Batch) := k.val.testBit s.val

def twinCode : Library
  | 0 => 0x79f1
  | 1 => 0x3314
  | 2 => 0xf72d
  | 3 => 0x1b1f
  | 4 => 0x4608
  | 5 => 0xf678
  | 6 => 0x34e3
  | 7 => 0x156f
  | 8 => 0xb746
  | 9 => 0x332a
  | 10 => 0x2e30
  | 11 => 0x1bb
  | 12 => 0x241
  | 13 => 0x5
  | 14 => 0
  | 15 => 0x6449
  | 16 => 0x888d
  | 17 => 0x5b88
  | 18 => 0x912c
  | 19 => 0xc3eb
  | 20 => 0xbe78
  | 21 => 0x6629
  | 22 => 0xc88a
  | 23 => 0xd14a
  | 24 => 0xc69a
  | 25 => 0xb1c0
  | 26 => 0x3ad2
  | 27 => 0x9dd
  | 28 => 0xd888
  | _ => 0

def twin (k : Binary) (s : Batch) (w : Digits) :=
  board twinCode 29 (key k) (pairInput s) w

/-- For the finite check, include both new inputs in the cone. -/
def extend (p : Library) (d : Nat) (q r : Bool) : Library := fun i =>
  if i=d then fill q else if i=d+1 then fill r else p i

theorem expanded (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits) :
    board p d k s w=board (extend p d (w 0) (w 1)) (d+2) k s (fun i => w (i+2)) := by
  unfold board
  apply congrArg (Wire.Stream.install 0 (packet s))
  funext i
  by_cases a : i=0
  · simp [tape,a]
  by_cases l : i≤d
  · simp [tape,a,l,show i≤d+2 by omega,extend,show i-1≠d by omega,
      show i-1≠d+1 by omega]
  by_cases b : i=d+1
  · subst i
    simp [tape,extend,fill_bit,l,show d+1-d-1=0 by omega]
  by_cases c : i=d+2
  · subst i
    simp [tape,extend,fill_bit,l,show d+2-d-1=1 by omega]
  simp [tape,a,l,show ¬i≤d+2 by omega,show i-(d+2)-1+2=i-d-1 by omega]

def clipped (z j : Nat) := slice z j &&& ones 16

theorem clipped_bit (p : Library) (k : Binary) (s : Input) (w : Digits)
    (j : Nat) (l : j<6) :
    (clipped (result p s 31 39 6) j).testBit k.val=
      run (board p 31 (key k) s w) 39 (-1+↑j) := by
  have g := slice_bit p 31 (key k) s w 39 6 j l
  rw [show -(↑(31:Nat):Int)-9+↑(39:Nat) = -1 by decide] at g
  rw [clipped,Nat.testBit_and,ones_bit,decide_eq_true k.isLt,Bool.and_true]
  exact g

end Rule30.Grid.Logic
