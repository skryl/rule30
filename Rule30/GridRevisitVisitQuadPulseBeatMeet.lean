import Rule30.GridRevisitVisitQuadPulseBeatNest

/-!
The longer terminal history survives every gain block. After the first transfer the same 26-trit word follows nine pulses, independent of the raw continuation.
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

namespace Quad.Pulse.Beat.Toggle.Meet

def coldStart := digits "20020201222021220202020202"
def fence := digits "20020201222121222012201220"
def tag (b : Bool) := if b then fence else coldStart

private def stage (b : Bool) : Nat → Trace
  | 0 => tag b
  | 1 => digits (if b then "20212121220121202001212" else "20212121212120202122120")
  | 2 => digits (if b then "200212221201220122120200" else "20021222120122021202020012")
  | 3 => digits (if b then "20020202021220202121222" else "2002020202122012122121212")
  | 4 => digits (if b then "2021220121221212220" else "20212201212120202121222")
  | 5 => digits (if b then "2002121212121212212002122" else "200212121212121220202122")
  | 6 => digits (if b then "200202020212220212122202" else "2002020202122220212122")
  | 7 => digits (if b then "2021220121212020122202" else "202122012121212121212")
  | 8 => digits (if b then "12222202120122120122" else "122222021201221201212")
  | 9 => digits (if b then "20021220002020122222021212212" else "20021220002020122222021212220")
  | _ => fence

private theorem t0 (b : Bool) : Works (stage b 0) (stage b 1) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t1 (b : Bool) : Works (stage b 1) (stage b 2) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t2 (b : Bool) : Works (stage b 2) (stage b 3) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t3 (b : Bool) : Works (stage b 3) (stage b 4) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t4 (b : Bool) : Works (stage b 4) (stage b 5) [true] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t5 (b : Bool) : Works (stage b 5) (stage b 6) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t6 (b : Bool) : Works (stage b 6) (stage b 7) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t7 (b : Bool) : Works (stage b 7) (stage b 8) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t8 (b : Bool) : Works (stage b 8) (stage b 9) [false] 0 := by
  cases b <;> apply Field.single <;> decide +kernel

private theorem t9 (b : Bool) : Works (stage b 9) (stage b 10) [false] 1 := by
  cases b <;> apply Field.single <;> decide +kernel

theorem carried (b : Bool) : Works (tag b) fence Wake.gain 9 :=
  Works.follow (t0 b) (Works.follow (t1 b) (Works.follow (t2 b) (Works.follow (t3 b) (Works.follow (t4 b) (Works.follow (t5 b) (Works.follow (t6 b) (Works.follow (t7 b) (Works.follow (t8 b) (t9 b)))))))))

end Quad.Pulse.Beat.Toggle.Meet

end Rule30.Grid.Revisit.Visit
