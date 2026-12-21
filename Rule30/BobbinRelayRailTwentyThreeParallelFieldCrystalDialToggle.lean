import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialDualRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A fresh bit at ray one controls a reversible update of both live-output
labels. The two-bit instruction is a Toffoli with a negative control.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Toggle
open Pair
variable {p : Pair.Bits}

def command (a : Bool) (p : Pair.Bits) : Pair.Bits :=
  (p.1,p.2 ^^ ((!p.1) && a))

def word (a : Bool) := 0x68ae14f1c4 ||| (a.toNat <<< 1)
def prior := digits "012120122020202020202020"

private def first : Bool → Pair.Bits → Trace
  | false, (false, false) => digits "2121212000001"
  | false, (false, true) => digits "21212120000001"
  | false, (true, false) => digits "212121200002"
  | false, (true, true) => digits "21212120021221"
  | true, (false, false) => digits "21212120000020"
  | true, (false, true) => digits "21212120000021"
  | true, (true, false) => digits "21212120001220"
  | true, (true, true) => digits "21212120021220"

private def middle : Pair.Bits → Trace
  | (false, false) => digits "2020020212121200012200"
  | (false, true) => digits "2020020212121200012201"
  | (true, false) => digits "2020020212121200012120"
  | (true, true) => digits "2020020212121200021222"

def signal : Pair.Bits → Trace
  | (false, false) => digits "2121201212"
  | (false, true) => digits "212121212"
  | (true, false) => digits "21200212"
  | (true, true) => digits "212212020"

private theorem left (a : Bool) (p : Pair.Bits) :
    Piece (label p) (first a p) 14 (word a % 2^14) := by
  obtain ⟨b,c⟩ := p
  apply piece (l:=12) <;> cases a <;> cases b <;> cases c <;> decide +kernel

private theorem center (a : Bool) (p : Pair.Bits) :
    Piece (first a p) (middle (command a p)) 14 14419 := by
  obtain ⟨b,c⟩ := p
  apply piece (l:=12) <;> cases a <;> cases b <;> cases c <;> decide +kernel

private theorem right (p : Pair.Bits) :
    Piece (middle p) (prior++signal p) 14 1674 := by
  obtain ⟨b,c⟩ := p
  apply piece (l:=12) <;> cases b <;> cases c <;> decide +kernel

theorem emit (a : Bool) (p : Pair.Bits) :
    Piece (label p) (prior++signal (command a p)) 42 (word a) := by
  have e : word a >>> 14 = 0x68ae14f1c4 >>> 14 := by cases a <;> decide
  apply Piece.join (l:=14) (m:=28) (left a p)
  rw [e]
  exact Piece.join (l:=14) (m:=14) (center a p) (right _)

end Toggle

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
