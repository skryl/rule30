import Rule30.GridRevisitVisitDuetData

namespace Rule30.Grid.Revisit.Visit.Duet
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

theorem link400 : Works (digits "2120121212122121220122020012120200121202001") (digits "2001220202120122121212121212220202120122020202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link401 : Works (digits "2001220202120122121212121212220202120122020202") (digits "20020202021220122120021212212002020012200121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link402 : Works (digits "20020202021220122120021212212002020012200121") (digits "20020200020212212121222020012201220200121202001") [true] 1 :=
  Field.single (by decide +kernel)

theorem link403 : Works (digits "20020200020212212121222020012201220200121202001") (digits "200202000121212012121212212121221200000202012202021") [true] 1 :=
  Field.single (by decide +kernel)

theorem link404 : Works (digits "200202000121212012121212212121221200000202012202021") (digits "20212121220121221212121201220122020212002122120021221") [false] 1 :=
  Field.single (by decide +kernel)

theorem link405 : Works (digits "20212121220121221212121201220122020212002122120021221") (digits "200212221201220122212122120012121212120020212122120020") [true] 1 :=
  Field.single (by decide +kernel)

theorem link406 : Works (digits "200212221201220122212122120012121212120020212122120020") (digits "200202020212202020202020122021212220212122202122121221") [false] 1 :=
  Field.single (by decide +kernel)

theorem link407 : Works (digits "200202020212202020202020122021212220212122202122121221") (digits "20020200020212222212002120202020200002122202012222012122") [true] 1 :=
  Field.single (by decide +kernel)

theorem link408 : Works (digits "20020200020212222212002120202020200002122202012222012122") (digits "202121220122012222202120122201220000202012222012220212") [false] 1 :=
  Field.single (by decide +kernel)

end Rule30.Grid.Revisit.Visit.Duet
