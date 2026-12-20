import Rule30.GridRevisitVisitCommandData

namespace Rule30.Grid.Revisit.Visit.Command
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

theorem stage0 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage1 : Works (digits "20020201222") (digits "2002020001220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage2 : Works (digits "2002020001220") (digits "2021212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage3 : Works (digits "2021212121") (digits "122021221") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage4 : Works (digits "122021221") (digits "122212122220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage5 : Works (digits "122212122220") (digits "122212122120200") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage6 : Works (digits "122212122120200") (digits "12221212212020020") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage7 : Works (digits "12221212212020020") (digits "20021220002020201220002122120") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage8 : Works (digits "20021220002020201220002122120") (digits "200202012221212201212121220202") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage9 : Works (digits "200202012221212201212121220202") (digits "2002020001220200202020202021222") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage10 : Works (digits "2002020001220200202020202021222") (digits "20212121212020021200212212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage11 : Works (digits "20212121212020021200212212121") (digits "12202122121212200021220122") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage12 : Works (digits "12202122121212200021220122") (digits "1222121222201212020012120200") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage13 : Works (digits "1222121222201212020012120200") (digits "122212122120200122000202012201") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage14 : Works (digits "122212122120200122000202012201") (digits "20021220002020201220002122121212122012201") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage15 : Works (digits "2002020001220") (digits "2002020001220122") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage16 : Works (digits "2002020001220122") (digits "20212121212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage17 : Works (digits "20212121212121") (digits "1220212212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage18 : Works (digits "1220212212121") (digits "2002122000202020212200") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage19 : Works (digits "2002122000202020212200") (digits "200202012221212200020") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage20 : Works (digits "200202012221212200020") (digits "2021212122012200002") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage21 : Works (digits "2021212122012200002") (digits "1220212212002120202") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage22 : Works (digits "1220212212002120202") (digits "20021220002020202122001212201") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage23 : Works (digits "20021220002020202122001212201") (digits "200212200020201222121212120200121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage24 : Works (digits "200212200020201222121212120200121") (digits "200212200020201222020122012121221") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage25 : Works (digits "200212200020201222020122012121221") (digits "200212200020201222020012120202122121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage26 : Works (digits "200212200020201222020012120202122121") (digits "200212200020201222020012120200121212002") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage27 : Works (digits "200212200020201222020012120200121212002") (digits "20021220002020122202001212020012120020202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage28 : Works (digits "12221212212020020") (digits "122212122120200202121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage29 : Works (digits "122212122120200202121") (digits "200212200020202012200021221201") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage30 : Works (digits "200212200020202012200021221201") (digits "200212200020201222120021222121202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage31 : Works (digits "200212200020201222120021222121202") (digits "20020201222121222012121212121200") [false] 1 := by
  apply Field.single
  decide +kernel

end Rule30.Grid.Revisit.Visit.Command
