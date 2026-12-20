import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The common suffix admits the alternate carrier from either
one-bit diagnostic. A pending pulse and the final high register
can use the same alternate marker.
-/

namespace Field.Write.Gate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d z : Bool}

def marker (b : Bool) := digits (if b then "2002121212" else "2002020202")

private theorem a0 : Works (digits "2002121212") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

private theorem a1 : Works (digits "20020202") (digits "2021220") [false] 1 := by
  apply single
  decide +kernel

private theorem a2 : Works (digits "2021220") (digits "200212121") [true] 1 := by
  apply single
  decide +kernel

private theorem a3 : Works (digits "200212121") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

private theorem a4 : Works (digits "20020202") (digits "202122") [false] 1 := by
  apply single
  decide +kernel

private theorem a5 : Works (digits "202122") (digits "1222") [false] 1 := by
  apply single
  decide +kernel

private theorem a6 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem a7 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply single
  decide +kernel

private theorem a8 : Works (digits "2002020202") (digits "202122") [false] 1 := by
  apply single
  decide +kernel

private theorem a9 : Works (digits "1222") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

private theorem a10 : Works (digits "1222") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

private theorem a11 : Works (digits "20021220002") (digits "20020201") [false] 1 := by
  apply single
  decide +kernel

private theorem a12 : Works (digits "20020201") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem a13 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem a14 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

theorem forward (c : Bool) : Works (marker c) (register (!c)) suffix (6+c.toNat) := by
  cases c
  · exact a8.follow (a5.follow (a9.follow (a10.follow (a11.follow (a12.follow (a13.follow (a14)))))))
  · exact a0.follow (a1.follow (a2.follow (a3.follow (a4.follow (a5.follow (a6.follow (a7)))))))

def altered (b : Bool) := present b ^^^ 1

theorem emitted (c z : Bool) :
    examine 15 (altered (signal c z)) [] (rest c z)
      (remain.reverse++marker (signal c z))=true := by
  cases c <;> cases z <;> decide +kernel

end Field.Write.Gate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
