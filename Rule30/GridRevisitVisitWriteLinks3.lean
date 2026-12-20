import Rule30.GridRevisitVisitWriteData

namespace Rule30.Grid.Revisit.Visit.Write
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

theorem link120 : Works (digits "200212201221200202121222021212002120121212122") (digits "20212122002122220122021220202120121") [true] 2 :=
  Field.single (by decide +kernel)

theorem link121 : Works (digits "20212122002122220122021220202120121") (digits "2002122121200212212122021221212220122") [true] 1 :=
  Field.single (by decide +kernel)

theorem link122 : Works (digits "2002122121200212212122021221212220122") (digits "200202002122012121200121212122012201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link123 : Works (digits "202122") (digits "2002121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link124 : Works (digits "2002121") (digits "20020") [false] 1 :=
  Field.single (by decide +kernel)

theorem link125 : Works (digits "20020") (digits "20020200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link126 : Works (digits "20020200") (digits "202121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link127 : Works (digits "20020200012201221201220") (digits "20020200012201221201220200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link128 : Works (digits "20020200012201221201220200") (digits "2002020001220122120122020012122") [true] 1 :=
  Field.single (by decide +kernel)

theorem link129 : Works (digits "2002020001220122120122020012122") (digits "200202000122012212012202001212200121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link130 : Works (digits "200202000122012212012202001212200121") (digits "20212121212121212122120122201220021") [false] 1 :=
  Field.single (by decide +kernel)

theorem link131 : Works (digits "20212121212121212122120122201220021") (digits "1220212212121220121212120021212121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link132 : Works (digits "1220212212121220121212120021212121") (digits "1222121222201212020012121212121212002") [true] 1 :=
  Field.single (by decide +kernel)

theorem link133 : Works (digits "1222121222201212020012121212121212002") (digits "1222121221202001220002020122212121221") [true] 1 :=
  Field.single (by decide +kernel)

theorem link134 : Works (digits "1222121221202001220002020122212121221") (digits "200212200020202012200021221212121220122012202122") [false] 0 :=
  Field.single (by decide +kernel)

theorem link135 : Works (digits "20021222120122020212012201212201") (digits "20020202021220012200021221202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link136 : Works (digits "20020202021220012200021221202") (digits "2002020002021221212200212020002") [true] 1 :=
  Field.single (by decide +kernel)

theorem link137 : Works (digits "2002020002021221212200212020002") (digits "2002020001212120121212020020202020202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link138 : Works (digits "2002020001212120121212020020202020202") (digits "2021212122012122121212120122012201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link139 : Works (digits "2021212122012122121212120122012201") (digits "20021222120122012221212212001212121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link140 : Works (digits "20021222120122012221212212001212121") (digits "20020202021220202020202012202121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link141 : Works (digits "20020202021220202020202012202121") (digits "20212201212212121222020020201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link142 : Works (digits "20212201212212121222020020201") (digits "200212121212121221202020202001220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link143 : Works (digits "200212121212121221202020202001220") (digits "200212200122020212122202020201221212") [true] 1 :=
  Field.single (by decide +kernel)

theorem link144 : Works (digits "200202000122012212012202001212200121") (digits "2021212121212121212212012220122002") [false] 1 :=
  Field.single (by decide +kernel)

theorem link145 : Works (digits "2021212121212121212212012220122002") (digits "122021221212122012121212002121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link146 : Works (digits "122021221212122012121212002121") (digits "20021220002020202122002120202021201212121") [false] 0 :=
  Field.single (by decide +kernel)

theorem link147 : Works (digits "20021220002020202122002120202021201212121") (digits "200202012221212200020201222220212121212121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link148 : Works (digits "200202012221212200020201222220212121212121") (digits "200202000122020020202020212122001220122012200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link149 : Works (digits "200202000122020020202020212122001220122012200") (digits "2021212121202002120021221200202020122120021") [false] 1 :=
  Field.single (by decide +kernel)

theorem link150 : Works (digits "2021212121202002120021221200202020122120021") (digits "2002122212012202021212212122120021220002020200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link151 : Works (digits "2002122212012202021212212122120021220002020200") (digits "20020202021220012201220121221201220122012121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link152 : Works (digits "20020202021220012201220121221201220122012121") (digits "200202000202122121220012201220212200122012200020") [true] 1 :=
  Field.single (by decide +kernel)

theorem link153 : Works (digits "200202000202122121220012201220212200122012200020") (digits "2002020001212120121212020212122202121212120002021") [true] 1 :=
  Field.single (by decide +kernel)

theorem link154 : Works (digits "2002020001212120121212020212122202121212120002021") (digits "202121212201212212121212000212212012201220122212") [false] 1 :=
  Field.single (by decide +kernel)

theorem link155 : Works (digits "2021212121202002") (digits "2002122212012202021") [true] 1 :=
  Field.single (by decide +kernel)

theorem link156 : Works (digits "2002122212012202021") (digits "2002020202122001220") [false] 1 :=
  Field.single (by decide +kernel)

theorem link157 : Works (digits "2002020202122001220") (digits "20020200020212212122") [true] 1 :=
  Field.single (by decide +kernel)

theorem link158 : Works (digits "20020200020212212122") (digits "202121220122012202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link159 : Works (digits "202121220122012202") (digits "1220002020202020") [false] 1 :=
  Field.single (by decide +kernel)

end Rule30.Grid.Revisit.Visit.Write
