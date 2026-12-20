import Rule30.GridRevisitVisitCommandBoard

namespace Rule30.Grid.Revisit.Visit.Write
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

/-!
All sixteen commands have the same width and completion time.
A variable number of full periods precedes the final operation.
-/
open Command (Opcode)

def plate (u : Opcode) : List Bool :=
  match u.val with
  | 0 => parse "0000011000011111011101101"
  | 1 => parse "0000111011010111111001000"
  | 2 => parse "0000101101010001111101110"
  | 3 => parse "0000011111100011001001111"
  | 4 => parse "0000011111000100011111011"
  | 5 => parse "0010000101111110110101001"
  | 6 => parse "1010111000001001111101010"
  | 7 => parse "0000011000011111011110101"
  | 8 => parse "1110000101001101100110110"
  | 9 => parse "0010010100001111111100110"
  | 10 => parse "0010000011111101011010011"
  | 11 => parse "0000101111111100001010110"
  | 12 => parse "1010111000010101010011110"
  | 13 => parse "0000011111111101010001100"
  | 14 => parse "0000101100011010101111101"
  | _ => parse "0010000110101010011111101"

def payload (u : Opcode) : Trace :=
  match u.val with
  | 0 => digits "200212221201220122212122120200122012"
  | 1 => digits "202121212201212020202120121212020012200212012221"
  | 2 => digits "202121212121212121222202121221201222012200212002"
  | 3 => digits "200212200122020212221200212012121212220212121212"
  | 4 => digits "200212200020201222020122012122121212121212121212121212120202"
  | 5 => digits "200202000122020020202020202021220121"
  | 6 => digits "202121212120200212002122121202020202"
  | 7 => digits "200212221201220122012121212200212201"
  | 8 => digits "200202002122012121200121212122012201"
  | 9 => digits "200212200020202012200021221212121220122012202122"
  | 10 => digits "200212200122020212122202020201221212"
  | 11 => digits "202121212201212212121212000212212012201220122212"
  | 12 => digits "200212200020201222220212012202121212"
  | 13 => digits "202121212201212120121212002020200121201222012201"
  | 14 => digits "200212221201220202120122012212121222020012120201"
  | _ => digits "200212200020201222020012200212002122121212120000"

def count (u : Opcode) : Nat :=
  match u.val with
  | 0 => 24
  | 1 => 23
  | 2 => 23
  | 3 => 23
  | 4 => 22
  | 5 => 24
  | 6 => 24
  | 7 => 24
  | 8 => 24
  | 9 => 23
  | 10 => 24
  | 11 => 23
  | 12 => 24
  | 13 => 23
  | 14 => 23
  | _ => 23

theorem constants (u : Opcode) :
    width (plate u)=428 ∧ 12*count u+(payload u).length=324 := by
  decide +revert +kernel

end Rule30.Grid.Revisit.Visit.Write
