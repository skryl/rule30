import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseWaveStock

/-!
The active half-step reads the handed-off cell even if that
cell was set separately. It then reproduces a four-trit marker
on the periodic receiver every 41 rays and 27 ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Wave

def cmd (d : Bool) := 0x77a9fbcaf0+d.toNat
def rest (b : Bool) := digits (if b then "2121212" else "2122120")
def mark (b : Bool) := digits (if b then "1212" else "2121")
def later := digits "02121221212212122120202122"

def First (b d : Bool) := Crystal.Piece (rest b) (later++mark d) 41 (cmd d)
def Following (d : Bool) := Crystal.Piece (mark d) (lead++mark d) 41 readWord

private theorem path00 : First false false := by
  unfold First
  apply Crystal.Piece.join (l:=14) (m:=27) (v:=digits "02020212002122120")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  apply Crystal.Piece.join (l:=14) (m:=13) (v:=digits "220202121222012200020201222")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  exact Crystal.piece (l:=11) (by decide) (by decide +kernel)

private theorem path01 : First false true := by
  unfold First
  apply Crystal.Piece.join (l:=14) (m:=27) (v:=digits "02020212121222212")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  apply Crystal.Piece.join (l:=14) (m:=13) (v:=digits "22020212122201220122201220")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  exact Crystal.piece (l:=11) (by decide) (by decide +kernel)

private theorem path10 : First true false := by
  unfold First
  apply Crystal.Piece.join (l:=14) (m:=27) (v:=digits "0202021200212212")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  apply Crystal.Piece.join (l:=14) (m:=13) (v:=digits "22020212122201220002020122")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  exact Crystal.piece (l:=11) (by decide) (by decide +kernel)

private theorem path11 : First true true := by
  unfold First
  apply Crystal.Piece.join (l:=14) (m:=27) (v:=digits "020202121212220")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  apply Crystal.Piece.join (l:=14) (m:=13) (v:=digits "220202121222012201222012")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  exact Crystal.piece (l:=11) (by decide) (by decide +kernel)

private theorem next0 : Following false := by
  unfold Following
  apply Crystal.Piece.join (l:=14) (m:=27) (v:=digits "20202021200202")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  apply Crystal.Piece.join (l:=14) (m:=13) (v:=digits "122020212122201220002122")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  exact Crystal.piece (l:=11) (by decide) (by decide +kernel)

private theorem next1 : Following true := by
  unfold Following
  apply Crystal.Piece.join (l:=14) (m:=27) (v:=digits "20202021212122")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  apply Crystal.Piece.join (l:=14) (m:=13) (v:=digits "1220202121222012201222012")
  · exact Crystal.piece (l:=12) (by decide) (by decide +kernel)
  exact Crystal.piece (l:=11) (by decide) (by decide +kernel)

theorem first (b d : Bool) : First b d := by
  cases b <;> cases d
  · exact path00
  · exact path01
  · exact path10
  exact path11

theorem following (b : Bool) : Following b := by
  cases b
  · exact next0
  exact next1

end Wave
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
