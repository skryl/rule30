import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedTest

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A 82-ray active record has a common 83-tick prefix on all six inputs. Its tail contains the two operands for the next division stage.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half
open Field.Crystal

def preamble := digits "00002122202001212020202122120122012201221212002121221201220201220212121200212200121"

def block : Nat := 0x3166d311a134103c87a

def tail : Nat → Trace
  | 0 => digits "2020212"
  | 1 => digits "202001220"
  | 2 => digits "202012221200212020"
  | 3 => digits "2020020202020202020000212220212202"
  | 4 => digits "2020021221212122020122201212020202120121212"
  | _ => digits "2020021221212122020021220121202001212121221212122001212020"

def code : Nat → Bits
  | 0 => (false,false)
  | 1 => (false,true)
  | 2 => (true,false)
  | 3 => (false,true)
  | 4 => (false,false)
  | _ => (true,true)

private theorem cross0_0 : Piece ((stack 0).reverse++Aligned.entry)
    (digits "02021212121212121212122201221201212") 14 0x87a := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross0_1 : Piece (digits "02021212121212121212122201221201212")
    (digits "0122001220122021221212020202020021220012201220") 14 0x40f := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross0_2 : Piece (digits "0122001220122021221212020202020021220012201220")
    (digits "2220200121202021200212212122121221201220122012201220212212") 14 0x2134 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross0_3 : Piece (digits "2220200121202021200212212122121221201220122012201220212212")
    (digits "0202020001212020122212122012200121202001220002020122012122121212121212") 14 0xc46 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross0_4 : Piece (digits "0202020001212020122212122012200121202001220002020122012122121212121212")
    (digits "121212020122212000202020122202121212120200121202001212020012122012121212121212012") 14 0x166d := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross0_5 : Piece (digits "121212020122212000202020122202121212120200121202001212020012122012121212121212012")
    (preamble++tail 0) 12 0xc := by
  apply piece (l:=10) <;> decide +kernel

private theorem across0 : Piece ((stack 0).reverse++Aligned.entry)
    (preamble++tail 0) 82 block := by
  apply Piece.join (l:=14) (m:=68) cross0_0
  apply Piece.join (l:=14) (m:=54) cross0_1
  apply Piece.join (l:=14) (m:=40) cross0_2
  apply Piece.join (l:=14) (m:=26) cross0_3
  exact Piece.join (l:=14) (m:=12) cross0_4 cross0_5

private theorem cross1_0 : Piece ((stack 1).reverse++Aligned.entry)
    (digits "0202121212121212121212121212121220212220201220") 14 0x87a := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross1_1 : Piece (digits "0202121212121212121212121212121220212220201220")
    (digits "01220012201220212212120202020200212200122012212012122012") 14 0x40f := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross1_2 : Piece (digits "01220012201220212212120202020200212200122012212012122012")
    (digits "222020012120202120021221212212122120122012201220122021220202020122") 14 0x2134 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross1_3 : Piece (digits "222020012120202120021221212212122120122012201220122021220202020122")
    (digits "020202000121202012221212201220012120200122000202012201212212121212020012120") 14 0xc46 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross1_4 : Piece (digits "020202000121202012221212201220012120200122000202012201212212121212020012120")
    (digits "121212020122212000202020122202121212120200121202001212020012122012121212121212121212") 14 0x166d := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross1_5 : Piece (digits "121212020122212000202020122202121212120200121202001212020012122012121212121212121212")
    (preamble++tail 1) 12 0xc := by
  apply piece (l:=10) <;> decide +kernel

private theorem across1 : Piece ((stack 1).reverse++Aligned.entry)
    (preamble++tail 1) 82 block := by
  apply Piece.join (l:=14) (m:=68) cross1_0
  apply Piece.join (l:=14) (m:=54) cross1_1
  apply Piece.join (l:=14) (m:=40) cross1_2
  apply Piece.join (l:=14) (m:=26) cross1_3
  exact Piece.join (l:=14) (m:=12) cross1_4 cross1_5

private theorem cross2_0 : Piece ((stack 2).reverse++Aligned.entry)
    (digits "0202121212121212121212121212201212012220122012221212121212") 14 0x87a := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross2_1 : Piece (digits "0202121212121212121212121212201212012220122012221212121212")
    (digits "012200122012202122121202020202002122001220122212121222020212121212") 14 0x40f := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross2_2 : Piece (digits "012200122012202122121202020202002122001220122212121222020212121212")
    (digits "222020012120202120021221212212122120122012201220122021220121221212201220212") 14 0x2134 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross2_3 : Piece (digits "222020012120202120021221212212122120122012201220122021220121221212201220212")
    (digits "020202000121202012221212201220012120200122000202012201212212121212002020202021220212") 14 0xc46 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross2_4 : Piece (digits "020202000121202012221212201220012120200122000202012201212212121212002020202021220212")
    (digits "1212120201222120002020201222021212121202001212020012120200121220121212121212120201221201212020") 14 0x166d := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross2_5 : Piece (digits "1212120201222120002020201222021212121202001212020012120200121220121212121212120201221201212020")
    (preamble++tail 2) 12 0xc := by
  apply piece (l:=10) <;> decide +kernel

private theorem across2 : Piece ((stack 2).reverse++Aligned.entry)
    (preamble++tail 2) 82 block := by
  apply Piece.join (l:=14) (m:=68) cross2_0
  apply Piece.join (l:=14) (m:=54) cross2_1
  apply Piece.join (l:=14) (m:=40) cross2_2
  apply Piece.join (l:=14) (m:=26) cross2_3
  exact Piece.join (l:=14) (m:=12) cross2_4 cross2_5

private theorem cross3_0 : Piece ((stack 3).reverse++Aligned.entry)
    (digits "020212121212121212121212121220121201220122020212012122121220021221200") 14 0x87a := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross3_1 : Piece (digits "020212121212121212121212121220121201220122020212012122121220021221200")
    (digits "01220012201220212212120202020200212200122012221200212020202000202002122012201220") 14 0x40f := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross3_2 : Piece (digits "01220012201220212212120202020200212200122012221200212020202000202002122012201220")
    (digits "22202001212020212002122121221212212012201220122012202122002120202021201220122221200012200") 14 0x2134 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross3_3 : Piece (digits "22202001212020212002122121221212212012201220122012202122002120202021201220122221200012200")
    (digits "02020200012120201222121220122001212020012200020201220121221212121201220200121212122201212120001212") 14 0xc46 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross3_4 : Piece (digits "02020200012120201222121220122001212020012200020201220121221212121201220200121212122201212120001212")
    (digits "1212120201222120002020201222021212121202001212020012120200121220121212121212122000202020000202001212020202020") 14 0x166d := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross3_5 : Piece (digits "1212120201222120002020201222021212121202001212020012120200121220121212121212122000202020000202001212020202020")
    (preamble++tail 3) 12 0xc := by
  apply piece (l:=10) <;> decide +kernel

private theorem across3 : Piece ((stack 3).reverse++Aligned.entry)
    (preamble++tail 3) 82 block := by
  apply Piece.join (l:=14) (m:=68) cross3_0
  apply Piece.join (l:=14) (m:=54) cross3_1
  apply Piece.join (l:=14) (m:=40) cross3_2
  apply Piece.join (l:=14) (m:=26) cross3_3
  exact Piece.join (l:=14) (m:=12) cross3_4 cross3_5

private theorem cross4_0 : Piece ((stack 4).reverse++Aligned.entry)
    (digits "0202121212121212121212121212201212012201220202120021221201220212201212212122201222") 14 0x87a := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross4_1 : Piece (digits "0202121212121212121212121212201212012201220202120021221201220212201212212122201222")
    (digits "0122001220122021221212020202020021220012201222120021202021221212020202120122012201222121200") 14 0x40f := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross4_2 : Piece (digits "0122001220122021221212020202020021220012201222120021202021221212020202120122012201222121200")
    (digits "222020012120202120021221212212122120122012201220122021220021202021221201220212020021221200212120202") 14 0x2134 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross4_3 : Piece (digits "222020012120202120021221212212122120122012201220122021220021202021221201220212020021221200212120202")
    (digits "0202020001212020122212122012200121202001220002020122012122121212120122020122012220122002122120000020202020200") 14 0xc46 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross4_4 : Piece (digits "0202020001212020122212122012200121202001220002020122012122121212120122020122012220122002122120000020202020200")
    (digits "1212120201222120002020201222021212121202001212020012120200121220121212121212122001220212121212122021222020122021212122") 14 0x166d := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross4_5 : Piece (digits "1212120201222120002020201222021212121202001212020012120200121220121212121212122001220212121212122021222020122021212122")
    (preamble++tail 4) 12 0xc := by
  apply piece (l:=10) <;> decide +kernel

private theorem across4 : Piece ((stack 4).reverse++Aligned.entry)
    (preamble++tail 4) 82 block := by
  apply Piece.join (l:=14) (m:=68) cross4_0
  apply Piece.join (l:=14) (m:=54) cross4_1
  apply Piece.join (l:=14) (m:=40) cross4_2
  apply Piece.join (l:=14) (m:=26) cross4_3
  exact Piece.join (l:=14) (m:=12) cross4_4 cross4_5

private theorem cross5_0 : Piece ((stack 5).reverse++Aligned.entry)
    (digits "020212121212121212121212121220121201220122020212002122120122020212212012202121221200202001212") 14 0x87a := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross5_1 : Piece (digits "020212121212121212121212121220121201220122020212002122120122020212212012202121221200202001212")
    (digits "0122001220122021221212020202020021220012201222120021202021221212020202020202021201212121212121222220212") 14 0x40f := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross5_2 : Piece (digits "0122001220122021221212020202020021220012201222120021202021221212020202020202021201212121212121222220212")
    (digits "222020012120202120021221212212122120122012201220122021220021202021221201220212122021212121212012121200121220002") 14 0x2134 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross5_3 : Piece (digits "222020012120202120021221212212122120122012201220122021220021202021221201220212122021212121212012121200121220002")
    (digits "02020200012120201222121220122001212020012200020201220121221212121201220201220122201220121200202020212201212201222220212012") 14 0xc46 := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross5_4 : Piece (digits "02020200012120201222121220122001212020012200020201220121221212121201220201220122201220121200202020212201212201222220212012")
    (digits "121212020122212000202020122202121212120200121202001212020012122012121212121212200122021212121202020212121212122120021222201220212012") 14 0x166d := by
  apply piece (l:=12) <;> decide +kernel

private theorem cross5_5 : Piece (digits "121212020122212000202020122202121212120200121202001212020012122012121212121212200122021212121202020212121212122120021222201220212012")
    (preamble++tail 5) 12 0xc := by
  apply piece (l:=10) <;> decide +kernel

private theorem across5 : Piece ((stack 5).reverse++Aligned.entry)
    (preamble++tail 5) 82 block := by
  apply Piece.join (l:=14) (m:=68) cross5_0
  apply Piece.join (l:=14) (m:=54) cross5_1
  apply Piece.join (l:=14) (m:=40) cross5_2
  apply Piece.join (l:=14) (m:=26) cross5_3
  exact Piece.join (l:=14) (m:=12) cross5_4 cross5_5

theorem front (hi : i≤5) :
    Piece ((stack i).reverse++Aligned.entry) (preamble++tail i) 82 block := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl
  · exact @across0
  · exact @across1
  · exact @across2
  · exact @across3
  · exact @across4
  · exact @across5

end Half

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
