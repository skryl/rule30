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

theorem stage96 : Works (digits "200212200020") (digits "20020201") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage97 : Works (digits "20020201") (digits "200202000") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage98 : Works (digits "200202000") (digits "2002020001") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage99 : Works (digits "2002020001") (digits "20212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage100 : Works (digits "12202122") (digits "20021220002020202") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage101 : Works (digits "20021220002020202") (digits "200212200020201222121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage102 : Works (digits "200212200020201222121") (digits "200212200020201222020122") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage103 : Works (digits "200212200020201222020122") (digits "2002122000202012220200121202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage104 : Works (digits "2002122000202012220200121202") (digits "2002020122212122220121212002") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage105 : Works (digits "2002020122212122220121212002") (digits "200202000122020020202021221202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage106 : Works (digits "200202000122020020202021221202") (digits "2021212121202002120021221212220") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage107 : Works (digits "2021212121202002120021221212220") (digits "1220212212121220002122012121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage108 : Works (digits "1220212212121220002122012121") (digits "20021220002020202122002120202121212000") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage109 : Works (digits "20021220002020202122002120202121212000") (digits "20021220002020122212121212120200012200212") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage110 : Works (digits "2002122000202012220201220121221") (digits "20021220002020122202001212020212122") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage111 : Works (digits "20021220002020122202001212020212122") (digits "20021220002020122202001212020012121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage112 : Works (digits "20021220002020122202001212020012121") (digits "20020201222121222201212120021220") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage113 : Works (digits "20020201222121222201212120021220") (digits "2021212122012121201212120021") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage114 : Works (digits "2021212122012121201212120021") (digits "122021221200202020200202121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage115 : Works (digits "122021221200202020200202121") (digits "122212122220122012121212122202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage116 : Works (digits "122212122220122012121212122202") (digits "20021220002020201220000121200212212020012") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage117 : Works (digits "200212200020202021220021") (digits "200212200020201222121212121202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage118 : Works (digits "200212200020201222121212121202") (digits "20021220002020122202012201212212121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage119 : Works (digits "20021220002020122202012201212212121") (digits "200212200020201222020012120202121221") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage120 : Works (digits "200212200020201222020012120202121221") (digits "200202012221212222012121200212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage121 : Works (digits "200202012221212222012121200212121") (digits "2002020001220200202020212212020020") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage122 : Works (digits "2002020001220200202020212212020020") (digits "20020200012201221212202021221201220202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage123 : Works (digits "20020200012201221212202021221201220202") (digits "202121212121212121212020000012121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage124 : Works (digits "202121212121212121212020000012121") (digits "1220212212121220012201221202001") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage125 : Works (digits "1220212212121220012201221202001") (digits "20021220002020202122002120202122202122120") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage126 : Works (digits "200212200020201222121212121202") (digits "200202012221212220122012121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage127 : Works (digits "200202012221212220122012121") (digits "202121212201212020012121") [false] 1 := by
  apply Field.single
  decide +kernel

end Rule30.Grid.Revisit.Visit.Command
