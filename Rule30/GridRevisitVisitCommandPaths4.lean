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

theorem stage128 : Works (digits "202121212201212020012121") (digits "122021221200202012201") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage129 : Works (digits "122021221200202012201") (digits "122212122220122012201220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage130 : Works (digits "122212122220122012201220") (digits "122212122120200122012201220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage131 : Works (digits "122212122120200122012201220") (digits "12221212212020020202012212122") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage132 : Works (digits "12221212212020020202012212122") (digits "1222121221202002021212121212201") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage133 : Works (digits "1222121221202002021212121212201") (digits "20021220002020201220002122120122202122120") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage134 : Works (digits "200212200020") (digits "20021220002020") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage135 : Works (digits "20021220002020") (digits "200212200020201222") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage136 : Works (digits "200212200020201222") (digits "2002122000202012220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage137 : Works (digits "2002122000202012220") (digits "2002122000202012220200") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage138 : Works (digits "2002122000202012220200") (digits "2002122000202012220200121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage139 : Works (digits "2002122000202012220200121") (digits "2002020122212122220121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage140 : Works (digits "2002020122212122220121") (digits "2021212122012121201") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage141 : Works (digits "2021212122012121201") (digits "12202122120020202") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage142 : Works (digits "12202122120020202") (digits "122212122220122012121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage143 : Works (digits "122212122220122012121") (digits "200212200020202012200001212002122") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage144 : Works (digits "200212200020202012200001212002122") (digits "20021220002020122212002122202122020") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage145 : Works (digits "20021220002020122212002122202122020") (digits "2002020122212122201212121212012121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage146 : Works (digits "2002020122212122201212121212012121") (digits "2021212122012120200202020212012120") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage147 : Works (digits "2021212122012120200202020212012120") (digits "122021221200202021220121221200") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage148 : Works (digits "122021221200202021220121221200") (digits "20021220002020202122001212002122212001212") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage149 : Works (digits "122212122220") (digits "1222121221202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage150 : Works (digits "1222121221202") (digits "122212122120200") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage151 : Works (digits "200212200020201222120021222121") (digits "20021220002020122202012201212212121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage152 : Works (digits "20021220002020122202012201212212121") (digits "2002020122212122221200212222012220") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage153 : Works (digits "2002020122212122221200212222012220") (digits "20212121220121212002122120020200") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage154 : Works (digits "20212121220121212002122120020200") (digits "122021221200202020212121212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage155 : Works (digits "122021221200202020212121212121") (digits "20021220002020202122001212121212120021221") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage156 : Works (digits "200212200020202012200021221") (digits "2002122000202012221200212221") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage157 : Works (digits "2002122000202012221200212221") (digits "200202012221212220121212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage158 : Works (digits "200202012221212220121212121") (digits "202121212201212020020202") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage159 : Works (digits "202121212201212020020202") (digits "1220212212002020212201") [false] 1 := by
  apply Field.single
  decide +kernel

end Rule30.Grid.Revisit.Visit.Command
