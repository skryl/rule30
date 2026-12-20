import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTally

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The two equally wide signed suffixes. The paths share many
intermediate markers. Each edge is independently evaluated by
the kernel before composing the four input cases for each sign.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


private theorem a0 : Works (digits "200202020") (digits "20020200") [true] 1 := by
  apply single
  decide +kernel

private theorem a1 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem a2 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem a3 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem a4 : Works (digits "200212200020") (digits "200212200020") [true] 1 := by
  apply single
  decide +kernel

private theorem a5 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply single
  decide +kernel

private theorem a6 : Works (digits "20020201222") (digits "20212121") [false] 1 := by
  apply single
  decide +kernel

private theorem a7 : Works (digits "20212121") (digits "20021222120") [true] 1 := by
  apply single
  decide +kernel

private theorem a8 : Works (digits "20021222120") (digits "200202020") [false] 1 := by
  apply single
  decide +kernel

private theorem a9 : Works (digits "200202020") (digits "2002020002") [true] 1 := by
  apply single
  decide +kernel

private theorem a10 : Works (digits "2002020002") (digits "20212122") [false] 1 := by
  apply single
  decide +kernel

private theorem a11 : Works (digits "20212122") (digits "20021221") [true] 1 := by
  apply single
  decide +kernel

private theorem a12 : Works (digits "20021221") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

private theorem a13 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply single
  decide +kernel

private theorem a14 : Works (digits "20212121212") (digits "20021222120") [true] 1 := by
  apply single
  decide +kernel

private theorem a15 : Works (digits "20021222120") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

private theorem a16 : Works (digits "20020202") (digits "202122") [false] 1 := by
  apply single
  decide +kernel

private theorem a17 : Works (digits "202122") (digits "1222") [false] 1 := by
  apply single
  decide +kernel

private theorem a18 : Works (digits "1222") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

private theorem a19 : Works (digits "1222") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

private theorem a20 : Works (digits "20021220002") (digits "20020201") [false] 1 := by
  apply single
  decide +kernel

private theorem a21 : Works (digits "20020201") (digits "2002020001") [true] 1 := by
  apply single
  decide +kernel

private theorem a22 : Works (digits "2002020001") (digits "20212121") [false] 1 := by
  apply single
  decide +kernel

private theorem a23 : Works (digits "20212122") (digits "2002122121") [true] 1 := by
  apply single
  decide +kernel

private theorem a24 : Works (digits "2002122121") (digits "20020200") [false] 1 := by
  apply single
  decide +kernel

private theorem a25 : Works (digits "2002121212") (digits "2002122001") [true] 1 := by
  apply single
  decide +kernel

private theorem a26 : Works (digits "2002122001") (digits "20020200") [false] 1 := by
  apply single
  decide +kernel

private theorem a27 : Works (digits "1220") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

private theorem a28 : Works (digits "2001220122012") (digits "2002122012212002") [true] 1 := by
  apply single
  decide +kernel

private theorem a29 : Works (digits "2002122012212002") (digits "20021220021221") [false] 1 := by
  apply single
  decide +kernel

private theorem a30 : Works (digits "20021220021221") (digits "20020200020") [false] 1 := by
  apply single
  decide +kernel

private theorem a31 : Works (digits "20020200020") (digits "2021212201") [false] 1 := by
  apply single
  decide +kernel

private theorem a32 : Works (digits "2021212201") (digits "200212212121") [true] 1 := by
  apply single
  decide +kernel

private theorem a33 : Works (digits "200212212121") (digits "200202002122") [false] 1 := by
  apply single
  decide +kernel

private theorem a34 : Works (digits "200202002122") (digits "2021212220") [false] 1 := by
  apply single
  decide +kernel

private theorem a35 : Works (digits "2021212220") (digits "200212212121") [true] 1 := by
  apply single
  decide +kernel

private theorem a36 : Works (digits "200212212121") (digits "2002020021") [false] 1 := by
  apply single
  decide +kernel

private theorem a37 : Works (digits "2002020021") (digits "200202001") [true] 1 := by
  apply single
  decide +kernel

private theorem a38 : Works (digits "200202001") (digits "20212121") [false] 1 := by
  apply single
  decide +kernel

private theorem a39 : Works (digits "20212121") (digits "20021222") [true] 1 := by
  apply single
  decide +kernel

private theorem a40 : Works (digits "20021222") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

private theorem a41 : Works (digits "200202020") (digits "2021220") [false] 1 := by
  apply single
  decide +kernel

private theorem a42 : Works (digits "2021220") (digits "200212121") [true] 1 := by
  apply single
  decide +kernel

private theorem a43 : Works (digits "200212121") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

private theorem a44 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem a45 : Works (digits "20020") (digits "20020") [true] 1 := by
  apply single
  decide +kernel

private theorem a46 : Works (digits "20212121212") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem a47 : Works (digits "20020201") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem a48 : Works (digits "1220") (digits "20021220002020") [false] 0 := by
  apply single
  decide +kernel

private theorem a49 : Works (digits "20021220002020") (digits "20020201222121") [false] 1 := by
  apply single
  decide +kernel

private theorem a50 : Works (digits "20020201222121") (digits "200202000122020020") [true] 1 := by
  apply single
  decide +kernel

private theorem a51 : Works (digits "200202000122020020") (digits "2021212121202002") [false] 1 := by
  apply single
  decide +kernel

private theorem a52 : Works (digits "2021212121202002") (digits "200212221201220202") [true] 1 := by
  apply single
  decide +kernel

private theorem a53 : Works (digits "200212221201220202") (digits "2120121") [true] 2 := by
  apply single
  decide +kernel

private theorem a54 : Works (digits "2120121") (digits "2001220202") [true] 1 := by
  apply single
  decide +kernel

private theorem a55 : Works (digits "2001220202") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

private theorem a56 : Works (digits "2002121212") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

private theorem a57 : Works (digits "1220") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

private theorem a58 : Works (digits "20021220002") (digits "20021220002") [true] 1 := by
  apply single
  decide +kernel

private theorem a59 : Works (digits "2001220122012") (digits "20012120") [false] 1 := by
  apply single
  decide +kernel

private theorem a60 : Works (digits "20012120") (digits "20021221200") [true] 1 := by
  apply single
  decide +kernel

private theorem a61 : Works (digits "20021221200") (digits "20020200") [false] 1 := by
  apply single
  decide +kernel

theorem follow (sub d c : Bool) :
    Works (endWord d c) (register (c ^^ d)) (finish sub) (gain sub d c) := by
  cases sub <;> cases d <;> cases c
  · exact a0.follow (a1.follow (a2.follow (a3.follow (a4.follow (a5.follow (a6.follow (a7.follow (a8.follow (a9.follow (a10.follow (a11.follow (a12.follow (a13.follow (a1.follow (a2.follow (a3.follow (a5)))))))))))))))))
  · exact a14.follow (a15.follow (a16.follow (a17.follow (a18.follow (a19.follow (a20.follow (a21.follow (a22.follow (a7.follow (a8.follow (a9.follow (a10.follow (a23.follow (a24.follow (a1.follow (a2.follow (a3)))))))))))))))))
  · exact a25.follow (a26.follow (a1.follow (a2.follow (a27.follow (a19.follow (a20.follow (a21.follow (a22.follow (a7.follow (a8.follow (a9.follow (a10.follow (a23.follow (a24.follow (a1.follow (a2.follow (a3)))))))))))))))))
  · exact a28.follow (a29.follow (a30.follow (a31.follow (a32.follow (a33.follow (a34.follow (a35.follow (a36.follow (a37.follow (a38.follow (a39.follow (a40.follow (a13.follow (a1.follow (a2.follow (a3.follow (a5)))))))))))))))))
  · exact a41.follow (a42.follow (a43.follow (a16.follow (a17.follow (a44.follow (a5.follow (a6.follow (a39.follow (a40.follow (a45.follow (a45.follow (a13.follow (a1.follow (a2.follow (a3.follow (a4.follow (a5)))))))))))))))))
  · exact a46.follow (a27.follow (a19.follow (a20.follow (a47.follow (a2.follow (a48.follow (a49.follow (a50.follow (a51.follow (a52.follow (a53.follow (a54.follow (a55.follow (a16.follow (a17.follow (a18.follow (a44)))))))))))))))))
  · exact a56.follow (a13.follow (a1.follow (a2.follow (a57.follow (a20.follow (a47.follow (a2.follow (a27.follow (a19.follow (a58.follow (a58.follow (a58.follow (a20.follow (a47.follow (a2.follow (a27.follow (a44)))))))))))))))))
  · exact a59.follow (a60.follow (a61.follow (a1.follow (a2.follow (a3.follow (a5.follow (a6.follow (a39.follow (a40.follow (a45.follow (a45.follow (a13.follow (a1.follow (a2.follow (a3.follow (a4.follow (a5)))))))))))))))))

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
