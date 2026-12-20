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

theorem stage32 : Works (digits "20020201222121222012121212121200") (digits "200202000122020020202021212212122") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage33 : Works (digits "200202000122020020202021212212122") (digits "20212121212020021200212212120202") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage34 : Works (digits "20212121212020021200212212120202") (digits "1220212212121220002122012201220") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage35 : Works (digits "1220212212121220002122012201220") (digits "20021220002020202122002120202121212020021") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage36 : Works (digits "2002020001220") (digits "20020200012201") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage37 : Works (digits "20020200012201") (digits "20020200012201221") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage38 : Works (digits "20020200012201221") (digits "2002020001220122120") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage39 : Works (digits "2002020001220122120") (digits "20020200012201221201220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage40 : Works (digits "20020200012201221201220") (digits "200202000122012212012202001") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage41 : Works (digits "200202000122012212012202001") (digits "2021212121212121212212012220") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage42 : Works (digits "2021212121212121212212012220") (digits "122021221212122012121212002") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage43 : Works (digits "122021221212122012121212002") (digits "2002122000202020212200212020202120121") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage44 : Works (digits "2002122000202020212200212020202120121") (digits "2002020122212122000202012222202121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage45 : Works (digits "2002020122212122000202012222202121") (digits "20212121220122000021222220212120") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage46 : Works (digits "20212121220122000021222220212120") (digits "12202122120021202021221202002") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage47 : Works (digits "12202122120021202021221202002") (digits "1222121222201220122012222120002") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage48 : Works (digits "1222121222201220122012222120002") (digits "20021220002020201220000121202020202120021") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage49 : Works (digits "20020201222") (digits "20212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage50 : Works (digits "20212121") (digits "12202122") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage51 : Works (digits "12202122") (digits "200212200020202021") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage52 : Works (digits "200212200020202021") (digits "20021220002020122212121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage53 : Works (digits "20021220002020122212121") (digits "2002020122212122201220") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage54 : Works (digits "2002020122212122201220") (digits "200202000122020020202020") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage55 : Works (digits "200202000122020020202020") (digits "2021212121202002120021") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage56 : Works (digits "2021212121202002120021") (digits "1220212212121220002") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage57 : Works (digits "1220212212121220002") (digits "12221212222012120200121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage58 : Works (digits "12221212222012120200121") (digits "12221212212020012200020") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage59 : Works (digits "12221212212020012200020") (digits "122212122120200202020021220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage60 : Works (digits "122212122120200202020021220") (digits "200212200020202012200021221200212202") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage61 : Works (digits "200212200020202012200021221200212202") (digits "20021220002020122212002122212120201222") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage62 : Works (digits "20021220002020122212002122212120201222") (digits "20021220002020122202012201212212121212121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage63 : Works (digits "1220212212121") (digits "200212200020202021220021") [false] 0 := by
  apply Field.single
  decide +kernel

end Rule30.Grid.Revisit.Visit.Command
