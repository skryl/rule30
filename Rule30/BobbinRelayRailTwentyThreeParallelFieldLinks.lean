import Rule30.BobbinRelayRailTwentyThreeParallelField

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Distinct local transfers used by the full-adder program.
Each step proves the prefix remaining after a fixed number
of twelve-tick cycles on a single 14- or 20-ray word.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Link

theorem e0 : Works (digits "1220") (digits "200212200") [false] 0 := by
  apply single
  decide +kernel

theorem e1 : Works (digits "1220") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

theorem e2 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

theorem e3 : Works (digits "1220") (digits "20021220002020") [false] 0 := by
  apply single
  decide +kernel

theorem e4 : Works (digits "12202122") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

theorem e5 : Works (digits "1222") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

theorem e6 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

theorem e7 : Works (digits "1222") (digits "20021220002020") [false] 0 := by
  apply single
  decide +kernel

theorem e8 : Works (digits "12221") (digits "2002122000202020") [false] 0 := by
  apply single
  decide +kernel

theorem e9 : Works (digits "2001220202") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

theorem e10 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

theorem e11 : Works (digits "2002020001") (digits "20212121") [false] 1 := by
  apply single
  decide +kernel

theorem e12 : Works (digits "20020200012202002") (digits "202121212120200") [false] 1 := by
  apply single
  decide +kernel

theorem e13 : Works (digits "200202000122020020") (digits "2021212121202002") [false] 1 := by
  apply single
  decide +kernel

theorem e14 : Works (digits "20020201") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

theorem e15 : Works (digits "20020201222") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

theorem e16 : Works (digits "20020201222") (digits "20212121") [false] 1 := by
  apply single
  decide +kernel

theorem e17 : Works (digits "20020201222") (digits "202121212") [false] 1 := by
  apply single
  decide +kernel

theorem e18 : Works (digits "20020201222121222") (digits "20212121220121") [false] 1 := by
  apply single
  decide +kernel

theorem e19 : Works (digits "20020202") (digits "202122") [false] 1 := by
  apply single
  decide +kernel

theorem e20 : Works (digits "20020202") (digits "2021220") [false] 1 := by
  apply single
  decide +kernel

theorem e21 : Works (digits "2002121") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

theorem e22 : Works (digits "200212121") (digits "200202020") [false] 1 := by
  apply single
  decide +kernel

theorem e23 : Works (digits "200212200") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

theorem e24 : Works (digits "20021220002") (digits "20020201") [false] 1 := by
  apply single
  decide +kernel

theorem e25 : Works (digits "200212200020") (digits "20020201") [false] 1 := by
  apply single
  decide +kernel

theorem e26 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply single
  decide +kernel

theorem e27 : Works (digits "20021220002020") (digits "200202012221") [false] 1 := by
  apply single
  decide +kernel

theorem e28 : Works (digits "20021220002020") (digits "20020201222121") [false] 1 := by
  apply single
  decide +kernel

theorem e29 : Works (digits "2002122000202012221") (digits "20020201222121222") [false] 1 := by
  apply single
  decide +kernel

theorem e30 : Works (digits "2002122001") (digits "20020200") [false] 1 := by
  apply single
  decide +kernel

theorem e31 : Works (digits "2002122002") (digits "20020200") [false] 1 := by
  apply single
  decide +kernel

theorem e32 : Works (digits "200212201221") (digits "2002122002") [false] 1 := by
  apply single
  decide +kernel

theorem e33 : Works (digits "20021222") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

theorem e34 : Works (digits "20021222120") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

theorem e35 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

theorem e36 : Works (digits "20212121") (digits "12202") [false] 1 := by
  apply single
  decide +kernel

theorem e37 : Works (digits "20212121") (digits "12202122") [false] 1 := by
  apply single
  decide +kernel

theorem e38 : Works (digits "202121212") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

theorem e39 : Works (digits "202122") (digits "1222") [false] 1 := by
  apply single
  decide +kernel

theorem e40 : Works (digits "2120") (digits "200212201221") [false] 0 := by
  apply single
  decide +kernel

theorem e41 : Works (digits "21201") (digits "2002122012212002") [false] 0 := by
  apply single
  decide +kernel

theorem e42 : Works (digits "1220") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

theorem e43 : Works (digits "12202") (digits "12221") [true] 1 := by
  apply single
  decide +kernel

theorem e44 : Works (digits "1222") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

theorem e45 : Works (digits "20020") (digits "20020") [true] 1 := by
  apply single
  decide +kernel

theorem e46 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply single
  decide +kernel

theorem e47 : Works (digits "200202000") (digits "2002020001") [true] 1 := by
  apply single
  decide +kernel

theorem e48 : Works (digits "20020201") (digits "200202000") [true] 1 := by
  apply single
  decide +kernel

theorem e49 : Works (digits "20020201") (digits "2002020001") [true] 1 := by
  apply single
  decide +kernel

theorem e50 : Works (digits "200202012221") (digits "20020200012202002") [true] 1 := by
  apply single
  decide +kernel

theorem e51 : Works (digits "20020201222121") (digits "200202000122020020") [true] 1 := by
  apply single
  decide +kernel

theorem e52 : Works (digits "200202020") (digits "200202000") [true] 1 := by
  apply single
  decide +kernel

theorem e53 : Works (digits "200212121") (digits "2002122001") [true] 1 := by
  apply single
  decide +kernel

theorem e54 : Works (digits "200212200") (digits "200212200") [true] 1 := by
  apply single
  decide +kernel

theorem e55 : Works (digits "20021220002") (digits "20021220002") [true] 1 := by
  apply single
  decide +kernel

theorem e56 : Works (digits "2002122000202020") (digits "2002122000202012221") [true] 1 := by
  apply single
  decide +kernel

theorem e57 : Works (digits "2002122012212002") (digits "202121") [true] 2 := by
  apply single
  decide +kernel

theorem e58 : Works (digits "2002122212012201") (digits "2120") [true] 2 := by
  apply single
  decide +kernel

theorem e59 : Works (digits "2002122212012202") (digits "21201") [true] 2 := by
  apply single
  decide +kernel

theorem e60 : Works (digits "200212221201220202") (digits "2120121") [true] 2 := by
  apply single
  decide +kernel

theorem e61 : Works (digits "20212121") (digits "20021222") [true] 1 := by
  apply single
  decide +kernel

theorem e62 : Works (digits "20212121") (digits "20021222120") [true] 1 := by
  apply single
  decide +kernel

theorem e63 : Works (digits "202121212120200") (digits "2002122212012202") [true] 1 := by
  apply single
  decide +kernel

theorem e64 : Works (digits "2021212121202002") (digits "200212221201220202") [true] 1 := by
  apply single
  decide +kernel

theorem e65 : Works (digits "20212121220121") (digits "2002122212012201") [true] 1 := by
  apply single
  decide +kernel

theorem e66 : Works (digits "202122") (digits "2002121") [true] 1 := by
  apply single
  decide +kernel

theorem e67 : Works (digits "2021220") (digits "200212121") [true] 1 := by
  apply single
  decide +kernel

theorem e68 : Works (digits "2120121") (digits "2001220202") [true] 1 := by
  apply single
  decide +kernel

end Link
end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
