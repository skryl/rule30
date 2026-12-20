import Rule30.GridRevisitVisitQuadPulseBeatMeetReset

/-!
A common field emits two distinct consecutive terminal histories, with the start of the second exactly 48 ticks later. This gap allows decrement or underflow at a single common position and date.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
def route := parse "1000111000111101"
def first := digits "200212200020201222120021222121202012221212002020"
def last := digits "2002020122212122000202"
def pair := first ++ last

private theorem t0 : Works fence (digits "2002020001220200202020202020202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t1 : Works (digits "2002020001220200202020202020202") (digits "20212121212020021200212212002") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t2 : Works (digits "20212121212020021200212212002") (digits "122021221212122000212201220122") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t3 : Works (digits "122021221212122000212201220122") (digits "200212200020202021220021202021212120200") [false] 0 := by
  apply Field.single;decide +kernel

private theorem t4 : Works (digits "200212200020202021220021202021212120200") (digits "200212200020201222121212121202000122002122") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t5 : Works (digits "200212200020201222121212121202000122002122") (digits "2002122000202012220201220121221212121212121212") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t6 : Works (digits "2002122000202012220201220121221212121212121212") (digits "200212200020201222020012120202121221200212222212") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t7 : Works (digits "200212200020201222020012120202121221200212222212") (digits "2002020122212122220121212002121212120002020122") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t8 : Works (digits "2002020122212122220121212002121212120002020122") (digits "2021212122012121201212120020202001212020202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t9 : Works (digits "2021212122012121201212120020202001212020202") (digits "12202122120020202020020202012202122020202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t10 : Works (digits "12202122120020202020020202012202122020202") (digits "1222121222201220121212121221212202120121212122") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t11 : Works (digits "1222121222201220121212121221212202120121212122") (digits "122212122120200122012222202120122121212121212121212") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t12 : Works (digits "122212122120200122012222202120122121212121212121212") (digits "1222121221202002020201222121202002122012200020201222012") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t13 : Works (digits "1222121221202002020201222121202002122012200020201222012") (digits "122212122120200202121212121221201220212121212122012201222") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t14 : Works (digits "122212122120200202121212121221201220212121212122012201222") (digits "2002122000202020122000212212012220212212002120202122121222021212020") [false] 0 := by
  apply Field.single;decide +kernel

private theorem t15 : Works (digits "2002122000202020122000212212012220212212002120202122121222021212020") pair [true] 1 := by
  apply Field.single;decide +kernel

theorem twin : Works fence pair route 14 :=
  t0.follow ( t1.follow ( t2.follow ( t3.follow ( t4.follow ( t5.follow ( t6.follow ( t7.follow ( t8.follow ( t9.follow ( t10.follow ( t11.follow ( t12.follow ( t13.follow ( t14.follow (t15)))))))))))))))

theorem length : Field.width route=278 := rfl

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo

end Rule30.Grid.Revisit.Visit
