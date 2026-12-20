import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Seventeen literal records give the same composite marker and
sixteen pulses from either incoming carry. The first twelve
trits form a high register and the following nineteen trits
announce an underflow if the first marker has already passed.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def gate := parse "11011010010110001"
def under := digits "2012221212121212020"
def result := register true ++ under

private theorem edge0 : Works (digits "20020201222") (digits "2002020001220") [true] 1 := by
  apply single
  decide +kernel

private theorem edge1 : Works (digits "2002020001220") (digits "2002020001220122") [true] 1 := by
  apply single
  decide +kernel

private theorem edge2 : Works (digits "2002020001220122") (digits "20212121212121") [false] 1 := by
  apply single
  decide +kernel

private theorem edge3 : Works (digits "20212121212121") (digits "2002122212012202") [true] 1 := by
  apply single
  decide +kernel

private theorem edge4 : Works (digits "2002122212012202") (digits "21201") [true] 2 := by
  apply single
  decide +kernel

private theorem edge5 : Works (digits "21201") (digits "2002122012212002") [false] 0 := by
  apply single
  decide +kernel

private theorem edge6 : Works (digits "2002122012212002") (digits "202121") [true] 2 := by
  apply single
  decide +kernel

private theorem edge7 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem edge8 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem edge9 : Works (digits "200212200020") (digits "20021220002020") [true] 1 := by
  apply single
  decide +kernel

private theorem edge10 : Works (digits "20021220002020") (digits "200202012221") [false] 1 := by
  apply single
  decide +kernel

private theorem edge11 : Works (digits "200202012221") (digits "20020200012202002") [true] 1 := by
  apply single
  decide +kernel

private theorem edge12 : Works (digits "20020200012202002") (digits "2002020001220122121") [true] 1 := by
  apply single
  decide +kernel

private theorem edge13 : Works (digits "2002020001220122121") (digits "202121212121212121") [false] 1 := by
  apply single
  decide +kernel

private theorem edge14 : Works (digits "202121212121212121") (digits "1220212212121220") [false] 1 := by
  apply single
  decide +kernel

private theorem edge15 : Works (digits "1220212212121220") (digits "20021220002020202122002120") [false] 0 := by
  apply single
  decide +kernel

private theorem edge16 : Works (digits "20021220002020202122002120") (digits "2002122000202012221212121212020") [true] 1 := by
  apply single
  decide +kernel

private theorem edge17 : Works (digits "200212200020") (digits "200212200020") [true] 1 := by
  apply single
  decide +kernel

private theorem edge18 : Works (digits "200202012221") (digits "2002020001220200") [true] 1 := by
  apply single
  decide +kernel

private theorem edge19 : Works (digits "2002020001220200") (digits "20020200012201221") [true] 1 := by
  apply single
  decide +kernel

private theorem edge20 : Works (digits "20020200012201221") (digits "2021212121212121") [false] 1 := by
  apply single
  decide +kernel

private theorem edge21 : Works (digits "2021212121212121") (digits "2002122212012202021") [true] 1 := by
  apply single
  decide +kernel

private theorem edge22 : Works (digits "2002122212012202021") (digits "200202020212200") [false] 1 := by
  apply single
  decide +kernel

private theorem edge23 : Works (digits "200202020212200") (digits "202122012121") [false] 1 := by
  apply single
  decide +kernel

private theorem edge24 : Works (digits "202122012121") (digits "20021212121212122") [true] 1 := by
  apply single
  decide +kernel

private theorem edge25 : Works (digits "20021212121212122") (digits "20020202021222") [false] 1 := by
  apply single
  decide +kernel

private theorem edge26 : Works (digits "20020202021222") (digits "2002020002021221") [true] 1 := by
  apply single
  decide +kernel

private theorem edge27 : Works (digits "2002020002021221") (digits "2002020001212120121") [true] 1 := by
  apply single
  decide +kernel

private theorem edge28 : Works (digits "2002020001212120121") (digits "20212121220121221") [false] 1 := by
  apply single
  decide +kernel

private theorem edge29 : Works (digits "20212121220121221") (digits "122021221200121") [false] 1 := by
  apply single
  decide +kernel

private theorem edge30 : Works (digits "122021221200121") (digits "20021220002020202122002122") [false] 0 := by
  apply single
  decide +kernel

private theorem edge31 : Works (digits "20021220002020202122002122") (digits "2002122000202012221212121212020") [true] 1 := by
  apply single
  decide +kernel

theorem plate (c : Bool) : Works (register c) result gate 16 := by
  cases c
  · exact edge0.follow (edge1.follow (edge2.follow (edge3.follow (edge4.follow (edge5.follow (edge6.follow (edge7.follow (edge8.follow (edge9.follow (edge10.follow (edge11.follow (edge12.follow (edge13.follow (edge14.follow (edge15.follow (edge16))))))))))))))))
  · exact edge17.follow (edge9.follow (edge10.follow (edge18.follow (edge19.follow (edge20.follow (edge21.follow (edge22.follow (edge23.follow (edge24.follow (edge25.follow (edge26.follow (edge27.follow (edge28.follow (edge29.follow (edge30.follow (edge31))))))))))))))))

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
