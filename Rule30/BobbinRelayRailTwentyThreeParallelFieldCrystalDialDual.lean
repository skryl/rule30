import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelayMark

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two adjacent, independent raw inputs and one M marker become four
separate temporal labels. One fixed word handles all eight cases.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Dual
open Adder Pair
variable {a₁ b₁ c₁ : Bool} {p : Pair.Bits}

def value (a b c : Bool) : Pair.Bits := (carryBit a b c, !(sum a b c))

def word (a b : Bool) := 0xf7d5ba4443554c ||| (a.toNat <<< 4) ||| (b.toNat <<< 5)

def prior := digits "200212212000002020212221200020201222"

private def first : Bool → Bool → Bool → Trace
  | false, false, false => digits "1212121212120001"
  | false, false, true => digits "12121212121201"
  | false, true, false => digits "12121212120001"
  | false, true, true => digits "121212121200001"
  | true, false, false => digits "12121212121201"
  | true, false, true => digits "121212121212002"
  | true, true, false => digits "1212121212121200"
  | true, true, true => digits "12121212121202"

private def middle : Pair.Bits → Trace
  | (false, false) => digits "120200212202021201220122"
  | (false, true) => digits "120200212202021201220002"
  | (true, false) => digits "120200212202021201220121"
  | (true, true) => digits "1202002122020212012200122"

private def third : Pair.Bits → Trace
  | (false, false) => digits "122002122220122202121222012201220"
  | (false, true) => digits "122002122220122202121222012200020"
  | (true, false) => digits "1220021222201222021212220122012121"
  | (true, true) => digits "12200212222012220212122201220012201"

def signal : Pair.Bits → Trace
  | (false, false) => digits "22012212"
  | (false, true) => digits "222121212"
  | (true, false) => digits "220212012"
  | (true, true) => digits "22202121212"

private theorem left (a b c : Bool) :
    Piece (register c) (first a b c) 14 (word a b % 2^14) := by
  apply piece (l:=12)
  · cases c <;> decide
  · cases a <;> cases b <;> cases c <;> decide +kernel

private theorem center (a b c : Bool) :
    Piece (first a b c) (middle (value a b c)) 14 0x110d := by
  apply piece (l:=12) <;> cases a <;> cases b <;> cases c <;> decide +kernel

private theorem narrow (p : Pair.Bits) : Piece (middle p) (third p) 14 0x1ba4 := by
  obtain ⟨a,b⟩ := p
  apply piece (l:=12) <;> cases a <;> cases b <;> decide +kernel

private theorem endPiece (p : Pair.Bits) : Piece (third p) (prior++signal p) 14 0x3df5 := by
  obtain ⟨a,b⟩ := p
  apply piece (l:=12) <;> cases a <;> cases b <;> decide +kernel

theorem emit (a b c : Bool) :
    Piece (register c) (prior++signal (value a b c)) 56 (word a b) := by
  have e : word a b >>> 14 = 0xf7d5ba4443554c >>> 14 := by
    cases a <;> cases b <;> decide
  apply Piece.join (l:=14) (m:=42) (left a b c)
  rw [e]
  exact Piece.join (l:=14) (m:=28) (center a b c)
    (Piece.join (l:=14) (m:=14) (narrow _) (endPiece _))

end Dual

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
