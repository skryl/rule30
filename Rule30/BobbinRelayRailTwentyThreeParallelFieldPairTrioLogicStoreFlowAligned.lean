import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowBoard
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystal

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A second bounded selector. Its 46 rays emit a common 48-trit preamble.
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

namespace Aligned
open Field.Crystal

def entry := digits "200202012221212220122012"

def prefix48 := digits "012121202002120121212121221212121212121212122221"

def cell46 : Nat := 0x78b9b77ab25

def tail : Nat → Trace
  | 0 => digits "2002121222021212220"
  | 1 => digits "2012220201222121212"
  | 2 => digits "20121212020212202012221212222021212"
  | 3 => digits "20121212020212202012221212200020202002021212"
  | _ => digits "2012121202021220201222121220002020021220122000202012201220"

def code : Nat → Bits
  | 0 => (false,true)
  | 1 => (true,true)
  | 2 => (false,false)
  | 3 => (true,true)
  | _ => (true,true)

private theorem cross0_0 : Piece ((stack 0).reverse++entry)
    (digits "2121212220202020202021221212020202") 12 0xb25 := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross0_1 : Piece (digits "2121212220202020202021221212020202")
    (digits "12212012120202012201220121202012202121212121212") 12 0x77a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross0_2 : Piece (digits "12212012120202012201220121202012202121212121212")
    (digits "2021220122020202002021212121221212020000212220201220212") 10 0x39b := by
  apply piece (l:=8) <;> decide +kernel

private theorem cross0_3 : Piece (digits "2021220122020202002021212121221212020000212220201220212")
    (prefix48++tail 0) 12 0x1e2 := by
  apply piece (l:=10) <;> decide +kernel

private theorem across0 :
    Piece ((stack 0).reverse++entry) (prefix48++tail 0) 46 cell46 := by
  apply Piece.join (l:=12) (m:=34) cross0_0
  apply Piece.join (l:=12) (m:=22) cross0_1
  exact Piece.join (l:=10) (m:=12) cross0_2 cross0_3

private theorem cross1_0 : Piece ((stack 1).reverse++entry)
    (digits "212121222020202020202122221201222012200212012") 12 0xb25 := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross1_1 : Piece (digits "212121222020202020202122221201222012200212012")
    (digits "12212012120202012201220121202012222012220200121202020") 12 0x77a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross1_2 : Piece (digits "12212012120202012201220121202012222012220200121202020")
    (digits "2021220122020202002021212121221212020002020212202120200002") 10 0x39b := by
  apply piece (l:=8) <;> decide +kernel

private theorem cross1_3 : Piece (digits "2021220122020202002021212121221212020002020212202120200002")
    (prefix48++tail 1) 12 0x1e2 := by
  apply piece (l:=10) <;> decide +kernel

private theorem across1 :
    Piece ((stack 1).reverse++entry) (prefix48++tail 1) 46 cell46 := by
  apply Piece.join (l:=12) (m:=34) cross1_0
  apply Piece.join (l:=12) (m:=22) cross1_1
  exact Piece.join (l:=10) (m:=12) cross1_2 cross1_3

private theorem cross2_0 : Piece ((stack 2).reverse++entry)
    (digits "2121212220202020202021222020212122012201222121222021212220212") 12 0xb25 := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross2_1 : Piece (digits "2121212220202020202021222020212122012201222121222021212220212")
    (digits "12212012120202012201220121202012220200121212202122121212222021212122") 12 0x77a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross2_2 : Piece (digits "12212012120202012201220121202012220200121212202122121212222021212122")
    (digits "2021220122020202002021212121221212020002020122020020212121212122121221200") 10 0x39b := by
  apply piece (l:=8) <;> decide +kernel

private theorem cross2_3 : Piece (digits "2021220122020202002021212121221212020002020122020020212121212122121221200")
    (prefix48++tail 2) 12 0x1e2 := by
  apply piece (l:=10) <;> decide +kernel

private theorem across2 :
    Piece ((stack 2).reverse++entry) (prefix48++tail 2) 46 cell46 := by
  apply Piece.join (l:=12) (m:=34) cross2_0
  apply Piece.join (l:=12) (m:=22) cross2_1
  exact Piece.join (l:=10) (m:=12) cross2_2 cross2_3

private theorem cross3_0 : Piece ((stack 3).reverse++entry)
    (digits "21212122202020202020212220202121220122012201212020012200212020202000") 12 0xb25 := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross3_1 : Piece (digits "21212122202020202020212220202121220122012201212020012200212020202000")
    (digits "1221201212020201220122012120201222020012121220212212121212121220012120201220") 12 0x77a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross3_2 : Piece (digits "1221201212020201220122012120201222020012121220212212121212121220012120201220")
    (digits "20212201220202020020212121212212120200020201220200202121212121221201222020212002122") 10 0x39b := by
  apply piece (l:=8) <;> decide +kernel

private theorem cross3_3 : Piece (digits "20212201220202020020212121212212120200020201220200202121212121221201222020212002122")
    (prefix48++tail 3) 12 0x1e2 := by
  apply piece (l:=10) <;> decide +kernel

private theorem across3 :
    Piece ((stack 3).reverse++entry) (prefix48++tail 3) 46 cell46 := by
  apply Piece.join (l:=12) (m:=34) cross3_0
  apply Piece.join (l:=12) (m:=22) cross3_1
  exact Piece.join (l:=10) (m:=12) cross3_2 cross3_3

private theorem cross4_0 : Piece ((stack 4).reverse++entry)
    (digits "2121212220202020202021222020212122012201220121202001220202020202121212120202020200") 12 0xb25 := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross4_1 : Piece (digits "2121212220202020202021222020212122012201220121202001220202020202121212120202020200")
    (digits "122120121202020122012201212020122202001212122021221212121212121201220202020122212121212120") 12 0x77a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross4_2 : Piece (digits "122120121202020122012201212020122202001212122021221212121212121201220202020122212121212120")
    (digits "20212201220202020020212121212212120200020201220200202121212121221201222121220000020202122202122012") 10 0x39b := by
  apply piece (l:=8) <;> decide +kernel

private theorem cross4_3 : Piece (digits "20212201220202020020212121212212120200020201220200202121212121221201222121220000020202122202122012")
    (prefix48++tail 4) 12 0x1e2 := by
  apply piece (l:=10) <;> decide +kernel

private theorem across4 :
    Piece ((stack 4).reverse++entry) (prefix48++tail 4) 46 cell46 := by
  apply Piece.join (l:=12) (m:=34) cross4_0
  apply Piece.join (l:=12) (m:=22) cross4_1
  exact Piece.join (l:=10) (m:=12) cross4_2 cross4_3

theorem front (hi : i≤4) :
    Piece ((stack i).reverse++entry) (prefix48++tail i) 46 cell46 := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl
  · exact @across0
  · exact @across1
  · exact @across2
  · exact @across3
  · exact @across4

end Aligned

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
