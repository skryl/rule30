import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowBoard
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystal
import Rule30.GridRevisitVisitQuadPulseBeatMeetConvert

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A common 62-ray entrance separates zero from positive counts up to four.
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

namespace Bounded
open Field.Crystal
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)

def prefix56 := digits "02020212012120012122012121201220212212001212201212120021"

def cell62 : Nat := 0x83b23ae5bd5e45a

def tail : Nat → Trace
  | 0 => digits "201220202120"
  | 1 => digits "201212121222201221212121200"
  | 2 => digits "2012120202122220121212002121212020122"
  | 3 => digits "2012120202122220122020202122202002020122201220122"
  | _ => digits "201212020212222012202020212222201221200212212002020202020202"

def code : Nat → Bits
  | 0 => (false,false)
  | 1 => (true,true)
  | 2 => (false,true)
  | 3 => (false,true)
  | _ => (true,false)

private theorem cross0_0 : Piece ((stack 0).reverse++fence)
    (digits "1202002120021212121200020200002122") 12 0x45a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross0_1 : Piece (digits "1202002120021212121200020200002122")
    (digits "2020202021221212121222021212120121212121212") 12 0xd5e := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross0_2 : Piece (digits "2020202021221212121222021212120121212121212")
    (digits "202121212120012122012121200212122201212220212122202") 12 0xe5b := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross0_3 : Piece (digits "202121212120012122012121200212122201212220212122202")
    (digits "020122012201220121201212212020020202122222220122000202020212") 12 0x23a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross0_4 : Piece (digits "020122012201220121201212212020020202122222220122000202020212")
    (prefix56++tail 0) 14 0x83b := by
  apply piece (l:=12) <;> decide +kernel

private theorem across0 :
    Piece ((stack 0).reverse++fence) (prefix56++tail 0) 62 cell62 := by
  apply Piece.join (l:=12) (m:=50) cross0_0
  apply Piece.join (l:=12) (m:=38) cross0_1
  apply Piece.join (l:=12) (m:=26) cross0_2
  exact Piece.join (l:=12) (m:=14) cross0_3 cross0_4

private theorem cross1_0 : Piece ((stack 1).reverse++fence)
    (digits "120200212002121212121212020020202020202020212212") 12 0x45a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross1_1 : Piece (digits "120200212002121212121212020020202020202020212212")
    (digits "20202020212212121212220212121201220122212122220122120200") 12 0xd5e := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross1_2 : Piece (digits "20202020212212121212220212121201220122212122220122120200")
    (digits "2021212121200121220121212002121222012122121212120122020020201220") 12 0xe5b := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross1_3 : Piece (digits "2021212121200121220121212002121222012122121212120122020020201220")
    (digits "02012201220122012120121221202002020212222222012202120121212120002122120") 12 0x23a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross1_4 : Piece (digits "02012201220122012120121221202002020212222222012202120121212120002122120")
    (prefix56++tail 1) 14 0x83b := by
  apply piece (l:=12) <;> decide +kernel

private theorem across1 :
    Piece ((stack 1).reverse++fence) (prefix56++tail 1) 62 cell62 := by
  apply Piece.join (l:=12) (m:=50) cross1_0
  apply Piece.join (l:=12) (m:=38) cross1_1
  apply Piece.join (l:=12) (m:=26) cross1_2
  exact Piece.join (l:=12) (m:=14) cross1_3 cross1_4

private theorem cross2_0 : Piece ((stack 2).reverse++fence)
    (digits "12020021200212121212121212121212122021221201212121220202020") 12 0x45a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross2_1 : Piece (digits "12020021200212121212121212121212122021221201212121220202020")
    (digits "202020202122121212122202121212012122000202020202020202020212212020") 12 0xd5e := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross2_2 : Piece (digits "202020202122121212122202121212012122000202020202020202020212212020")
    (digits "202121212120012122012121200212122201212220122012202012202121212002121221212") 12 0xe5b := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross2_3 : Piece (digits "202121212120012122012121200212122201212220122012202012202121212002121221212")
    (digits "0201220122012201212012122120200202021222222201220121212001212121221212122120121212") 12 0x23a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross2_4 : Piece (digits "0201220122012201212012122120200202021222222201220121212001212121221212122120121212")
    (prefix56++tail 2) 14 0x83b := by
  apply piece (l:=12) <;> decide +kernel

private theorem across2 :
    Piece ((stack 2).reverse++fence) (prefix56++tail 2) 62 cell62 := by
  apply Piece.join (l:=12) (m:=50) cross2_0
  apply Piece.join (l:=12) (m:=38) cross2_1
  apply Piece.join (l:=12) (m:=26) cross2_2
  exact Piece.join (l:=12) (m:=14) cross2_3 cross2_4

private theorem cross3_0 : Piece ((stack 3).reverse++fence)
    (digits "12020021200212121212121212121212122020202122212122202121221200212212012") 12 0x45a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross3_1 : Piece (digits "12020021200212121212121212121212122020202122212122202121221200212212012")
    (digits "202020202122121212122202121212012122000202020212020212122121220121222021212122012") 12 0xd5e := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross3_2 : Piece (digits "202020202122121212122202121212012122000202020212020212122121220121222021212122012")
    (digits "2021212121200121220121212002121222012122201220122020122012202121212002122121221200212200") 12 0xe5b := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross3_3 : Piece (digits "2021212121200121220121212002121222012122201220122020122012202121212002122121221200212200")
    (digits "0201220122012201212012122120200202021222222201220121212001212121212121212121212201221200212201220") 12 0x23a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross3_4 : Piece (digits "0201220122012201212012122120200202021222222201220121212001212121212121212121212201221200212201220")
    (prefix56++tail 3) 14 0x83b := by
  apply piece (l:=12) <;> decide +kernel

private theorem across3 :
    Piece ((stack 3).reverse++fence) (prefix56++tail 3) 62 cell62 := by
  apply Piece.join (l:=12) (m:=50) cross3_0
  apply Piece.join (l:=12) (m:=38) cross3_1
  apply Piece.join (l:=12) (m:=26) cross3_2
  exact Piece.join (l:=12) (m:=14) cross3_3 cross3_4

private theorem cross4_0 : Piece ((stack 4).reverse++fence)
    (digits "1202002120021212121212121212121212202020212221212200121200012200122012201212121220") 12 0x45a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross4_1 : Piece (digits "1202002120021212121212121212121212202020212221212200121200012200122012201212121220")
    (digits "20202020212212121212220212121201212200020202021202021212220212221200212202121222201222220") 12 0xd5e := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross4_2 : Piece (digits "20202020212212121212220212121201212200020202021202021212220212221200212202121222201222220")
    (digits "202121212120012122012121200212122201212220122012202012201220212122212121221212020202020021221212") 12 0xe5b := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross4_3 : Piece (digits "202121212120012122012121200212122201212220122012202012201220212122212121221212020202020021221212")
    (digits "02012201220122012120121221202002020212222222012201212120012121212121212122202020020212121212120021220012") 12 0x23a := by
  apply piece (l:=10) <;> decide +kernel

private theorem cross4_4 : Piece (digits "02012201220122012120121221202002020212222222012201212120012121212121212122202020020212121212120021220012")
    (prefix56++tail 4) 14 0x83b := by
  apply piece (l:=12) <;> decide +kernel

private theorem across4 :
    Piece ((stack 4).reverse++fence) (prefix56++tail 4) 62 cell62 := by
  apply Piece.join (l:=12) (m:=50) cross4_0
  apply Piece.join (l:=12) (m:=38) cross4_1
  apply Piece.join (l:=12) (m:=26) cross4_2
  exact Piece.join (l:=12) (m:=14) cross4_3 cross4_4

theorem front (hi : i≤4) :
    Piece ((stack i).reverse++fence) (prefix56++tail i) 62 cell62 := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl
  · exact @across0
  · exact @across1
  · exact @across2
  · exact @across3
  · exact @across4

end Bounded

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
