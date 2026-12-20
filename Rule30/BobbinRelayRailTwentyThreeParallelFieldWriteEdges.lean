import Rule30.BobbinRelayRailTwentyThreeParallelFieldWrite

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All four decisions take the same eight final records. The
low input pin with low carry adds one more pulse.
-/

namespace Field.Write
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def start (c : Bool) :=
  digits (if c then "20122020021220002122" else "201220200202001220")

def inside : Bool → Bool → Trace
  | false,false => digits "02120121202002120021212122"
  | false,true => digits "021201212020021201212120021212"
  | true,false => digits "212122202021212122220121212"
  | true,true => digits "2121222020212121222021221212"

def endWord : Bool → Bool → Trace
  | false,false => digits "20212121212"
  | false,true => digits "200202012221212"
  | true,false => digits "2001220122012"
  | true,true => digits "2002020012120"

def plus (d c : Bool) := d && (!c)

private theorem w0 : Works (digits "20212121212") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem w1 : Works (digits "1220") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

private theorem w2 : Works (digits "20021220002") (digits "20021220002") [true] 1 := by
  apply single
  decide +kernel

private theorem w3 : Works (digits "20021220002") (digits "20020201") [false] 1 := by
  apply single
  decide +kernel

private theorem w4 : Works (digits "20020201") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem w5 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem w6 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem w7 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply single
  decide +kernel

private theorem w8 : Works (digits "200202012221212") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem w9 : Works (digits "1220") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

private theorem w10 : Works (digits "1222") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

private theorem w11 : Works (digits "2001220122012") (digits "20012120202") [false] 1 := by
  apply single
  decide +kernel

private theorem w12 : Works (digits "20012120202") (digits "202020202") [false] 1 := by
  apply single
  decide +kernel

private theorem w13 : Works (digits "202020202") (digits "2002121221") [true] 1 := by
  apply single
  decide +kernel

private theorem w14 : Works (digits "2002121221") (digits "20020201") [false] 1 := by
  apply single
  decide +kernel

private theorem w15 : Works (digits "2002020012120") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

theorem follow (d c : Bool) : Works (endWord d c) (register c) suffix (6+(plus d c).toNat) := by
  cases d <;> cases c
  · exact w0.follow (w1.follow (w2.follow (w3.follow (w4.follow (w5.follow (w6.follow (w7)))))))
  · exact w8.follow (w5.follow (w9.follow (w10.follow (w3.follow (w4.follow (w5.follow (w6)))))))
  · exact w11.follow (w12.follow (w13.follow (w14.follow (w4.follow (w5.follow (w6.follow (w7)))))))
  · exact w15.follow (w5.follow (w9.follow (w10.follow (w3.follow (w4.follow (w5.follow (w6)))))))

end Field.Write

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
