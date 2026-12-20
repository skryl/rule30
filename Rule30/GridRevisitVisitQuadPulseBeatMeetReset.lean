import Rule30.GridRevisitVisitQuadPulseBeatMeetStock

/-!
A single balanced 354-ray word turns either ordinary marker into the same 26-trit countdown terminator. Both paths emit exactly twenty preceding pulses.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Reset
def route := parse "110110100110110100000"
private def stage (b : Bool) : Nat → Trace
  | 0 => Field.register b
  | 1 => digits (if b then "20021220002020122" else "2002020001220")
  | 2 => digits (if b then "200212200020201222" else "2002020001220122")
  | 3 => digits (if b then "2002020122212122" else "202121212121212")
  | 4 => digits (if b then "2002020001220200202" else "2002122212012202")
  | 5 => digits (if b then "2002020001220122121220" else "212012")
  | 6 => digits (if b then "202121212121212121212" else "2002122012212002")
  | 7 => digits (if b then "20021222120122020212012121" else "2021212")
  | 8 => digits (if b then "2002020202122001220002122" else "1220")
  | 9 => digits (if b then "2021220121212121222212" else "20021220002020")
  | 10 => digits (if b then "200212121212121220202120" else "200212200020201222")
  | 11 => digits (if b then "20021220012202021200212212" else "20021220002020122202")
  | 12 => digits (if b then "2002020021212221212020202" else "20020201222121222")
  | 13 => digits (if b then "20020200121202001220200202020" else "2002020001220200202020")
  | 14 => digits (if b then "2002020012202020212212012122121212" else "20020200012201221212202")
  | 15 => digits (if b then "202121212121212121221212121201212" else "202121212121212121212")
  | 16 => digits (if b then "200212221201220202120122120122012122" else "20021222120122020212012121")
  | 17 => digits (if b then "2002020202122001220002122012201220" else "2002020202122001220002122")
  | 18 => digits (if b then "202122012121212122221212220212012" else "2021220121212121222212")
  | 19 => digits (if b then "1222220212012212012122120200212" else "122222021201221201212")
  | 20 => digits (if b then "200212200020201222220212122201212020000" else "20021220002020122222021212220")
  | _ => fence

private theorem s0 (b : Bool) : Works (stage b 0) (stage b 1) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s1 (b : Bool) : Works (stage b 1) (stage b 2) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s2 (b : Bool) : Works (stage b 2) (stage b 3) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s3 (b : Bool) : Works (stage b 3) (stage b 4) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s4 (b : Bool) : Works (stage b 4) (stage b 5) [true] (if b then 1 else 2) := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s5 (b : Bool) : Works (stage b 5) (stage b 6) [false] (if b then 1 else 0) := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s6 (b : Bool) : Works (stage b 6) (stage b 7) [true] (if b then 1 else 2) := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s7 (b : Bool) : Works (stage b 7) (stage b 8) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s8 (b : Bool) : Works (stage b 8) (stage b 9) [false] (if b then 1 else 0) := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s9 (b : Bool) : Works (stage b 9) (stage b 10) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s10 (b : Bool) : Works (stage b 10) (stage b 11) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s11 (b : Bool) : Works (stage b 11) (stage b 12) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s12 (b : Bool) : Works (stage b 12) (stage b 13) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s13 (b : Bool) : Works (stage b 13) (stage b 14) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s14 (b : Bool) : Works (stage b 14) (stage b 15) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s15 (b : Bool) : Works (stage b 15) (stage b 16) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s16 (b : Bool) : Works (stage b 16) (stage b 17) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s17 (b : Bool) : Works (stage b 17) (stage b 18) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s18 (b : Bool) : Works (stage b 18) (stage b 19) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s19 (b : Bool) : Works (stage b 19) (stage b 20) [false] 0 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem s20 (b : Bool) : Works (stage b 20) (stage b 21) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem half (b : Bool) : Works (Field.register b) (stage b 9) (route.take 9) 9 := by
  cases b
  · exact (Works.follow (s0 false) (Works.follow (s1 false) (Works.follow (s2 false) (Works.follow (s3 false) (Works.follow (s4 false) (Works.follow (s5 false) (Works.follow (s6 false) (Works.follow (s7 false) (s8 false)))))))))
  · exact (Works.follow (s0 true) (Works.follow (s1 true) (Works.follow (s2 true) (Works.follow (s3 true) (Works.follow (s4 true) (Works.follow (s5 true) (Works.follow (s6 true) (Works.follow (s7 true) (s8 true)))))))))

theorem recode (b : Bool) : Works (Field.register b) fence route 20 :=
  Works.follow (half b) (Works.follow (s9 b) (Works.follow (s10 b) (Works.follow (s11 b) (Works.follow (s12 b) (Works.follow (s13 b) (Works.follow (s14 b) (Works.follow (s15 b) (Works.follow (s16 b) (Works.follow (s17 b) (Works.follow (s18 b) (Works.follow (s19 b) (s20 b))))))))))))

theorem lateRoute : Works (digits "212012") fence (route.drop 5) 14 :=
  (Works.follow (s5 false) (Works.follow (s6 false) (Works.follow (s7 false) (Works.follow (s8 false) (Works.follow (s9 false) (Works.follow (s10 false) (Works.follow (s11 false) (Works.follow (s12 false) (Works.follow (s13 false) (Works.follow (s14 false) (Works.follow (s15 false) (Works.follow (s16 false) (Works.follow (s17 false) (Works.follow (s18 false) (Works.follow (s19 false) (s20 false))))))))))))))))

end Quad.Pulse.Beat.Toggle.Meet.Lane.Reset

end Rule30.Grid.Revisit.Visit
