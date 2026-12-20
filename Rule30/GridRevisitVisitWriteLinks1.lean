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

theorem link40 : Works (digits "1220002020202020202020202") (digits "20021220002020122212122212122201220") [false] 0 :=
  Field.single (by decide +kernel)

theorem link41 : Works (digits "20021220002020122212122212122201220") (digits "200212200020201222020122012122121220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link42 : Works (digits "200212200020201222020122012122121220") (digits "20021220002020122202001212020212122202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link43 : Works (digits "20021220002020122202001212020212122202") (digits "2002122000202012220200121202001212121222") [true] 1 :=
  Field.single (by decide +kernel)

theorem link44 : Works (digits "2002122000202012220200121202001212121222") (digits "20021220002020122202001212020012120021220202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link45 : Works (digits "20021220002020122202001212020012120021220202") (digits "2002122000202012220200121202001212012202021202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link46 : Works (digits "2002122000202012220200121202001212012202021202") (digits "20020201222121222201212120021221200121201220") [false] 1 :=
  Field.single (by decide +kernel)

theorem link47 : Works (digits "20020201222121222201212120021221200121201220") (digits "20020200012202002020202122120200202020000212220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link48 : Works (digits "20020200012202002020202122120200202020000212220") (digits "2002020001220122121220202122120122020202120122121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link49 : Works (digits "2002020001220122121220202122120122020202120122121") (digits "20020200012201221200202121212121221212122202122121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link50 : Works (digits "20020200012201221200202121212121221212122202122121") (digits "202121212121212121222202121221201222012200212002") [false] 1 :=
  Field.single (by decide +kernel)

theorem link51 : Works (digits "2002122000202020212200212020202120121") (digits "200212200020201222121212121202021222201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link52 : Works (digits "200212200020201222121212121202021222201") (digits "200212200020201222020122012122121212121200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link53 : Works (digits "200212200020201222020122012122121212121200") (digits "2002020122212122221200212222012220200121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link54 : Works (digits "2002020122212122221200212222012220200121") (digits "20212121220121212002122120020200122020202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link55 : Works (digits "20212121220121212002122120020200122020202") (digits "200212221201220122120021221200212202021212201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link56 : Works (digits "200212221201220122120021221200212202021212201") (digits "20020202021220201222121212121212220121222") [false] 1 :=
  Field.single (by decide +kernel)

theorem link57 : Works (digits "20020202021220201222121212121212220121222") (digits "202122012122121212200121202012201220000") [false] 1 :=
  Field.single (by decide +kernel)

theorem link58 : Works (digits "202122012122121212200121202012201220000") (digits "20021212121212122120202121222201221212121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link59 : Works (digits "20021212121212122120202121222201221212121") (digits "200212200122020212122202020202020200122002") [true] 1 :=
  Field.single (by decide +kernel)

theorem link60 : Works (digits "200212200122020212122202020202020200122002") (digits "200212200122020212222012212121212000122012121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link61 : Works (digits "200212200122020212222012212121212000122012121") (digits "200212200122020212221200212012121212220212121212") [true] 1 :=
  Field.single (by decide +kernel)

theorem link62 : Works (digits "20020200012201221201220") (digits "202121212121212121221") [false] 1 :=
  Field.single (by decide +kernel)

theorem link63 : Works (digits "202121212121212121221") (digits "122021221212122012121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link64 : Works (digits "122021221212122012121") (digits "2002122000202020212200212020202") [false] 0 :=
  Field.single (by decide +kernel)

theorem link65 : Works (digits "2002122000202020212200212020202") (digits "20021220002020122212121212120202122") [true] 1 :=
  Field.single (by decide +kernel)

theorem link66 : Works (digits "20021220002020122212121212120202122") (digits "200202012221212220122012121212202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link67 : Works (digits "200202012221212220122012121212202") (digits "20212121220121202001212121221") [false] 1 :=
  Field.single (by decide +kernel)

theorem link68 : Works (digits "20212121220121202001212121221") (digits "1220212212002020122012201221") [false] 1 :=
  Field.single (by decide +kernel)

theorem link69 : Works (digits "1220212212002020122012201221") (digits "12221212222012201220122012121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link70 : Works (digits "12221212222012201220122012121") (digits "122212122120200122012201220002020") [true] 1 :=
  Field.single (by decide +kernel)

theorem link71 : Works (digits "122212122120200122012201220002020") (digits "12221212212020020202012212122120000") [true] 1 :=
  Field.single (by decide +kernel)

theorem link72 : Works (digits "12221212212020020202012212122120000") (digits "12221212212020020212121212122012202021") [true] 1 :=
  Field.single (by decide +kernel)

theorem link73 : Works (digits "12221212212020020212121212122012202021") (digits "122212122120200202121220012120200122001") [true] 1 :=
  Field.single (by decide +kernel)

theorem link74 : Works (digits "122212122120200202121220012120200122001") (digits "2002122000202020122000212212012201212201220212012121") [false] 0 :=
  Field.single (by decide +kernel)

theorem link75 : Works (digits "2002122000202020122000212212012201212201220212012121") (digits "20021220002020122212002122212120202020202021201212121221") [true] 1 :=
  Field.single (by decide +kernel)

theorem link76 : Works (digits "20021220002020122212002122212120202020202021201212121221") (digits "200212200020201222020122012122121212121212121212121212120202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link77 : Works (digits "20212121") (digits "20021222120") [true] 1 :=
  Field.single (by decide +kernel)

theorem link78 : Works (digits "20021222120") (digits "20020202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link79 : Works (digits "20020202") (digits "202122") [false] 1 :=
  Field.single (by decide +kernel)

end Rule30.Grid.Revisit.Visit.Write
