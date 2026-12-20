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

theorem link0 : Works (digits "20020201") (digits "202121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link1 : Works (digits "202121") (digits "1220") [false] 1 :=
  Field.single (by decide +kernel)

theorem link2 : Works (digits "1220") (digits "200212200020") [false] 0 :=
  Field.single (by decide +kernel)

theorem link3 : Works (digits "1220212212121") (digits "20021220002020202122002") [false] 0 :=
  Field.single (by decide +kernel)

theorem link4 : Works (digits "20021220002020202122002") (digits "200202012221212200020201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link5 : Works (digits "200202012221212200020201") (digits "2002020001220200202020202121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link6 : Works (digits "2002020001220200202020202121") (digits "20020200012201221212202021221") [true] 1 :=
  Field.single (by decide +kernel)

theorem link7 : Works (digits "20020200012201221212202021221") (digits "20020200012201221200202121212121221") [true] 1 :=
  Field.single (by decide +kernel)

theorem link8 : Works (digits "20020200012201221200202121212121221") (digits "2002020001220122120122020202020012201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link9 : Works (digits "2002020001220122120122020202020012201") (digits "200202000122012212012202001212201222120") [true] 1 :=
  Field.single (by decide +kernel)

theorem link10 : Works (digits "200202000122012212012202001212201222120") (digits "20212121212121212122120122201220121200") [false] 1 :=
  Field.single (by decide +kernel)

theorem link11 : Works (digits "20212121212121212122120122201220121200") (digits "200212221201220202120122012122012201220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link12 : Works (digits "200212221201220202120122012122012201220") (digits "212012121212200021221200212121") [true] 2 :=
  Field.single (by decide +kernel)

theorem link13 : Works (digits "212012121212200021221200212121") (digits "200122020212012200122020212222") [true] 1 :=
  Field.single (by decide +kernel)

theorem link14 : Works (digits "200122020212012200122020212222") (digits "2002020202122012220122002121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link15 : Works (digits "2002020202122012220122002121") (digits "2002020002021221212121212020002") [true] 1 :=
  Field.single (by decide +kernel)

theorem link16 : Works (digits "2002020002021221212121212020002") (digits "20020200012121201212121220202020202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link17 : Works (digits "20020200012121201212121220202020202") (digits "20212121220121221212121202012201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link18 : Works (digits "20212121220121221212121202012201") (digits "200212221201220122212122120200122012") [true] 1 :=
  Field.single (by decide +kernel)

theorem link19 : Works (digits "200212200020") (digits "200212200020") [true] 1 :=
  Field.single (by decide +kernel)

theorem link20 : Works (digits "20021220002020") (digits "20020201222121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link21 : Works (digits "20020201222121") (digits "200202000122020020") [true] 1 :=
  Field.single (by decide +kernel)

theorem link22 : Works (digits "200202000122020020") (digits "2002020001220122121220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link23 : Works (digits "2002020001220122121220") (digits "20212121212121212121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link24 : Works (digits "20212121212121212121") (digits "20021222120122020212012121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link25 : Works (digits "20021222120122020212012121") (digits "2002020202122001220002122") [false] 1 :=
  Field.single (by decide +kernel)

theorem link26 : Works (digits "2002020202122001220002122") (digits "200202000202122121220021202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link27 : Works (digits "200202000202122121220021202") (digits "200202000121212012121202002020") [true] 1 :=
  Field.single (by decide +kernel)

theorem link28 : Works (digits "200202000121212012121202002020") (digits "20020200012202002020202020202020202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link29 : Works (digits "20020200012202002020202020202020202") (digits "200202000122012212122020212220200121202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link30 : Works (digits "200202000122012212122020212220200121202") (digits "2002020001220122120020212121212122212121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link31 : Works (digits "2002020001220122120020212121212122212121") (digits "200202000122012212012202020202001212020000") [true] 1 :=
  Field.single (by decide +kernel)

theorem link32 : Works (digits "200202000122012212012202020202001212020000") (digits "20212121212121212122120122120012120001") [false] 1 :=
  Field.single (by decide +kernel)

theorem link33 : Works (digits "20212121212121212122120122120012120001") (digits "12202122121212201212121220212212002") [false] 1 :=
  Field.single (by decide +kernel)

theorem link34 : Works (digits "12202122121212201212121220212212002") (digits "122212122220121202001212121212202020202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link35 : Works (digits "122212122220121202001212121212202020202") (digits "20021220002020201220000121212201220202021201212121") [false] 0 :=
  Field.single (by decide +kernel)

theorem link36 : Works (digits "20021220002020201220000121212201220202021201212121") (digits "2002020122212122012122202121220121212122021222021") [false] 1 :=
  Field.single (by decide +kernel)

theorem link37 : Works (digits "2002020122212122012122202121220121212122021222021") (digits "202121212201212020202120121212020012200212012221") [false] 1 :=
  Field.single (by decide +kernel)

theorem link38 : Works (digits "200202000202122121220021202") (digits "20212122012201220202020") [false] 1 :=
  Field.single (by decide +kernel)

theorem link39 : Works (digits "20212122012201220202020") (digits "1220002020202020202020202") [false] 1 :=
  Field.single (by decide +kernel)

end Rule30.Grid.Revisit.Visit.Write
