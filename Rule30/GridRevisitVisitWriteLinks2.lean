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

theorem link80 : Works (digits "202122") (digits "1222") [false] 1 :=
  Field.single (by decide +kernel)

theorem link81 : Works (digits "1222") (digits "200212200020") [false] 0 :=
  Field.single (by decide +kernel)

theorem link82 : Works (digits "2021212121212121212212012220") (digits "20021222120122020212012201212201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link83 : Works (digits "20021222120122020212012201212201") (digits "2120121212122000212212002") [true] 2 :=
  Field.single (by decide +kernel)

theorem link84 : Works (digits "2120121212122000212212002") (digits "2002122012212002121221212201212120") [false] 0 :=
  Field.single (by decide +kernel)

theorem link85 : Works (digits "2002122012212002121221212201212120") (digits "20212121201220200212121") [true] 2 :=
  Field.single (by decide +kernel)

theorem link86 : Works (digits "20212121201220200212121") (digits "122021220121212020201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link87 : Works (digits "122021220121212020201") (digits "12221212222021212212002") [true] 1 :=
  Field.single (by decide +kernel)

theorem link88 : Works (digits "12221212222021212212002") (digits "20021220002020201220002122001220122") [false] 0 :=
  Field.single (by decide +kernel)

theorem link89 : Works (digits "20021220002020201220002122001220122") (digits "20020201222121220121212020021202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link90 : Works (digits "20020201222121220121212020021202") (digits "200202000122020020202020202021220121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link91 : Works (digits "200202000122020020") (digits "2021212121202002") [false] 1 :=
  Field.single (by decide +kernel)

theorem link92 : Works (digits "2021212121202002") (digits "200212221201220202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link93 : Works (digits "200212221201220202") (digits "2120121") [true] 2 :=
  Field.single (by decide +kernel)

theorem link94 : Works (digits "2120121") (digits "2001220202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link95 : Works (digits "2001220202") (digits "20020202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link96 : Works (digits "122212122120200202121") (digits "12221212212020020212122") [true] 1 :=
  Field.single (by decide +kernel)

theorem link97 : Works (digits "12221212212020020212122") (digits "200212200020202012200021221201220") [false] 0 :=
  Field.single (by decide +kernel)

theorem link98 : Works (digits "200212200020202012200021221201220") (digits "20021220002020122212002122212120202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link99 : Works (digits "20021220002020122212002122212120202") (digits "200202012221212220121212121212000") [false] 1 :=
  Field.single (by decide +kernel)

theorem link100 : Works (digits "200202012221212220121212121212000") (digits "20020200012202002020202121221212201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link101 : Works (digits "20020200012202002020202121221212201") (digits "202121212120200212002122121202020202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link102 : Works (digits "212012121212200021221200212121") (digits "20012202021201220012202021222201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link103 : Works (digits "20012202021201220012202021222201") (digits "20021220012201220122020012121212121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link104 : Works (digits "20021220012201220122020012121212121") (digits "20020200212200020201220200122012201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link105 : Works (digits "20020200212200020201220200122012201") (digits "20020200121202001212212122202121212121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link106 : Works (digits "20020200121202001212212122202121212121") (digits "202121212200212212000002122202121222") [false] 1 :=
  Field.single (by decide +kernel)

theorem link107 : Works (digits "202121212200212212000002122202121222") (digits "200212221201220122012121212200212201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link108 : Works (digits "200202000122020020202020") (digits "202121212120200212002122") [false] 1 :=
  Field.single (by decide +kernel)

theorem link109 : Works (digits "202121212120200212002122") (digits "1220212212121220002122") [false] 1 :=
  Field.single (by decide +kernel)

theorem link110 : Works (digits "1220212212121220002122") (digits "12221212222012120200121202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link111 : Works (digits "12221212222012120200121202") (digits "12221212212020012200020201220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link112 : Works (digits "12221212212020012200020201220") (digits "200212200020202012200021221212121220122") [false] 0 :=
  Field.single (by decide +kernel)

theorem link113 : Works (digits "200212200020202012200021221212121220122") (digits "20021220002020122212002122212122201221212121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link114 : Works (digits "20021220002020122212002122212122201221212121") (digits "20021220002020122202012201212212121220012201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link115 : Works (digits "20021220002020122202012201212212121220012201") (digits "2002020122212122221200212222012220122012202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link116 : Works (digits "2002020122212122221200212222012220122012202") (digits "20212121220121212002122120020200202020202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link117 : Works (digits "20212121220121212002122120020200202020202") (digits "2002122212012201221200212212002122002122121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link118 : Works (digits "2002122212012201221200212212002122002122121") (digits "2120122000202020202020200212122201") [true] 2 :=
  Field.single (by decide +kernel)

theorem link119 : Works (digits "2120122000202020202020200212122201") (digits "200212201221200202121222021212002120121212122") [false] 0 :=
  Field.single (by decide +kernel)

end Rule30.Grid.Revisit.Visit.Write
