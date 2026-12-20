import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalCell

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Finite forward checks for all three persistent phase offsets.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
theorem move0 : Piece (mark 0) (prefix54++mark 0) 82 cell := by
  apply Piece.join (l:=10) (m:=72) (v:=digits "212020202002122012121212121212002021212121202001212020212")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=62) (v:=digits "212020202122121212121220212201220212122120021221212020202122120")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=52) (v:=digits "212212012202001212121212121221212121212121212121212212012202001212120")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=42) (v:=digits "1221201212012220122121220002020122012200121200021221201212012220122121220012")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=32) (v:=digits "22121212201212212121221200212212121201220202121222121212201212212121221200212212122")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=22) (v:=digits "021220202021221201220122012122121212201212121222021220202021221201220122012122121212201220")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=12) (v:=digits "121212012121212121222121212120122020212002122222121212012121212121222121212120122020212002122220")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=6) (m:=6) (v:=digits "0121212122120021221200212212002122020122020202120121212122120021221200212212002122020122020202120122")
  · exact piece (l:=4) (by decide) (by decide +kernel)
  exact piece (l:=4) (by decide) (by decide +kernel)

theorem move22 : Piece (mark 22) (prefix54++mark 22) 82 cell := by
  apply Piece.join (l:=10) (m:=72) (v:=digits "21202020200212201212121212121200202121212120200121202020200212201212121212122012")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=62) (v:=digits "212020202122121212121220212201220212122120021221212020202122121212121220212201220122212")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=52) (v:=digits "2122120122020012121212121212212121212121212121212122120122020012121212121212212121212122202002")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=42) (v:=digits "122120121201222012212122000202012201220012120002122120121201222012212122000202012201220012120002020122")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=32) (v:=digits "221212122012122121212212002122121212012202021212221212122012122121212212002122121212012202021212221212020212")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=22) (v:=digits "0212202020212212012201220121221212122012121212220212202020212212012201220121221212122012121212220212202020202001220")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=12) (v:=digits "1212120121212121212221212121201220202120021222221212120121212121212221212121201220202120021222221212120121212121200212012")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=6) (m:=6) (v:=digits "01212121221200212212002122120021220201220202021201212121221200212212002122120021220201220202021201212121221200212212002121212")
  · exact piece (l:=4) (by decide) (by decide +kernel)
  exact piece (l:=4) (by decide) (by decide +kernel)

theorem move47 : Piece (mark 47) (prefix54++mark 47) 82 cell := by
  apply Piece.join (l:=10) (m:=72) (v:=digits "212020202002122012121212121212002021212121202001212020202002122012121212121212002021212121202001212020012")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=62) (v:=digits "212020202122121212121220212201220212122120021221212020202122121212121220212201220212122120021221212020202122220")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=52) (v:=digits "212212012202001212121212121221212121212121212121212212012202001212121212121221212121212121212121212212012202001212020")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=42) (v:=digits "12212012120122201221212200020201220122001212000212212012120122201221212200020201220122001212000212212012120122201221212201212")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=32) (v:=digits "2212121220121221212122120021221212120122020212122212121220121221212122120021221212120122020212122212121220121221212122120021221200212")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=22) (v:=digits "02122020202122120122012201212212121220121212122202122020202122120122012201212212121220121212122202122020202122120122012201212212121220002122")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=10) (m:=12) (v:=digits "1212120121212121212221212121201220202120021222221212120121212121212221212121201220202120021222221212120121212121212221212121201220202120021221212212")
  · exact piece (l:=8) (by decide) (by decide +kernel)
  apply Piece.join (l:=6) (m:=6) (v:=digits "0121212122120021221200212212002122020122020202120121212122120021221200212212002122020122020202120121212122120021221200212212002122020122020202120202120")
  · exact piece (l:=4) (by decide) (by decide +kernel)
  exact piece (l:=4) (by decide) (by decide +kernel)

theorem next (hn : 2≤n) (h : mode x n i j) (d : drop x n=wire s) (r : admitted j) :
    mode (steps x 54) (n+82) i j ∧ drop (steps x 54) (n+82)=s := by
  rcases r with rfl|rfl|rfl
  · exact advance move0 hn h d
  · exact advance move22 hn h d
  · exact advance move47 hn h d

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
