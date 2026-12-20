import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoSwitch

/-!
The positive command passes into a four-pulse fence. The zero command takes a shorter route to the nine-trit mode used by the three-state arithmetic recoder.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch
def omega3 := digits "202121212"
def pass := digits "2021212200"

private theorem pass0 : Works pass (digits "2002122121200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass1 : Works (digits "2002122121200") (digits "2002020021") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass2 : Works (digits "2002020021") (digits "20020200121202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass3 : Works (digits "20020200121202") (digits "20020200122020202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass4 : Works (digits "20020200122020202") (digits "2021212121212121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass5 : Works (digits "2021212121212121") (digits "2002122212012202021") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass6 : Works (digits "2002122212012202021") (digits "200202020212200") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass7 : Works (digits "200202020212200") (digits "20212201212121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass8 : Works (digits "20212201212121") (digits "2002121212121212202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass9 : Works (digits "2002121212121212202") (digits "200212200122020212002") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass10 : Works (digits "200212200122020212002") (digits "20020200212122212120") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass11 : Works (digits "20020200212122212120") (digits "2002020012120200122020") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass12 : Works (digits "2002020012120200122020") (digits "200202001220202021221201") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass13 : Works (digits "200202001220202021221201") (digits "20212121212121212122121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass14 : Works (digits "20212121212121212122121") (digits "2002122212012202021201221") [true] 1 := by
  apply Field.single;decide +kernel

private theorem pass15 : Works (digits "2002122212012202021201221") (digits "2002020202122001220002") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass16 : Works (digits "2002020202122001220002") (digits "20212201212121212222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass17 : Works (digits "20212201212121212222") (digits "122222021201221201") [false] 1 := by
  apply Field.single;decide +kernel

private theorem pass18 : Works (digits "122222021201221201") (digits "200212200020201222220212122") [false] 0 := by
  apply Field.single;decide +kernel

private theorem pass19 : Works (digits "200212200020201222220212122") fence [false] 1 := by
  apply Field.single;decide +kernel

theorem pass_ok : Works pass fence Clamp.body 19 :=
  pass0.follow ( pass1.follow ( pass2.follow ( pass3.follow ( pass4.follow ( pass5.follow ( pass6.follow ( pass7.follow ( pass8.follow ( pass9.follow ( pass10.follow ( pass11.follow ( pass12.follow ( pass13.follow ( pass14.follow ( pass15.follow ( pass16.follow ( pass17.follow ( pass18.follow (pass19)))))))))))))))))))
def returning := digits "202122"

private theorem returning0 : Works returning (digits "2002121") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning1 : Works (digits "2002121") (digits "200212200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning2 : Works (digits "200212200") (digits "20020") [false] 1 := by
  apply Field.single;decide +kernel

private theorem returning3 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning4 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem returning5 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem returning6 : Works (digits "1220") (digits "1222") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning7 : Works (digits "1222") (digits "1222") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning8 : Works (digits "1222") (digits "200212200") [false] 0 := by
  apply Field.single;decide +kernel

private theorem returning9 : Works (digits "200212200") (digits "200212200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning10 : Works (digits "200212200") (digits "200212200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning11 : Works (digits "200212200") (digits "20020") [false] 1 := by
  apply Field.single;decide +kernel

private theorem returning12 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem returning13 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem returning14 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem returning15 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply Field.single;decide +kernel

private theorem returning16 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem returning17 : Works (digits "20020201222") omega3 [false] 1 := by
  apply Field.single;decide +kernel

theorem returning_ok : Works returning omega3 body 16 :=
  returning0.follow ( returning1.follow ( returning2.follow ( returning3.follow ( returning4.follow ( returning5.follow ( returning6.follow ( returning7.follow ( returning8.follow ( returning9.follow ( returning10.follow ( returning11.follow ( returning12.follow ( returning13.follow ( returning14.follow ( returning15.follow ( returning16.follow (returning17)))))))))))))))))
end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch

end Rule30.Grid.Revisit.Visit
