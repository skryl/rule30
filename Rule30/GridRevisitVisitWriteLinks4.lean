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

theorem link160 : Works (digits "1220002020202020") (digits "122222021201212121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link161 : Works (digits "122222021201212121") (digits "12222202120122020202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link162 : Works (digits "12222202120122020202") (digits "12222202120122012201220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link163 : Works (digits "12222202120122012201220") (digits "1222220212012200122012202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link164 : Works (digits "1222220212012200122012202") (digits "200212200020201222220212012202121212") [false] 0 :=
  Field.single (by decide +kernel)

theorem link165 : Works (digits "200202000122012212012202001") (digits "200202000122012212012202001212200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link166 : Works (digits "200202000122012212012202001212200") (digits "20020200012201221201220200121220012120") [true] 1 :=
  Field.single (by decide +kernel)

theorem link167 : Works (digits "20020200012201221201220200121220012120") (digits "20020200012201221201220200121220012120200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link168 : Works (digits "20020200012201221201220200121220012120200") (digits "202121212121212121221201222012200212201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link169 : Works (digits "202121212121212121221201222012200212201") (digits "2002122212012202021201220121220122222021202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link170 : Works (digits "2002122212012202021201220121220122222021202") (digits "2002020202122001220002122120200122012202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link171 : Works (digits "2002020202122001220002122120200122012202") (digits "20020200020212212122002120200020201222121222") [true] 1 :=
  Field.single (by decide +kernel)

theorem link172 : Works (digits "20020200020212212122002120200020201222121222") (digits "20212122012201220202020200020200122020021") [false] 1 :=
  Field.single (by decide +kernel)

theorem link173 : Works (digits "20212122012201220202020200020200122020021") (digits "1220002020202020202020202120021221212121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link174 : Works (digits "1220002020202020202020202120021221212121") (digits "20021220002020122212122212122201220122012201212121") [false] 0 :=
  Field.single (by decide +kernel)

theorem link175 : Works (digits "20021220002020122212122212122201220122012201212121") (digits "2002122000202012220201220121221212201221200202021222") [true] 1 :=
  Field.single (by decide +kernel)

theorem link176 : Works (digits "2002122000202012220201220121221212201221200202021222") (digits "200212200020201222020012120202121222021212220122012201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link177 : Works (digits "200212200020201222020012120202121222021212220122012201") (digits "2002020122212122220121212002121212222212000121202002") [false] 1 :=
  Field.single (by decide +kernel)

theorem link178 : Works (digits "2002020122212122220121212002121212222212000121202002") (digits "202121212201212120121212002020200121201222012201") [false] 1 :=
  Field.single (by decide +kernel)

theorem link179 : Works (digits "200212200020201222121212121202") (digits "200212200020201222020122012122121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link180 : Works (digits "200212200020201222020122012122121") (digits "20020201222121222212002122220122") [false] 1 :=
  Field.single (by decide +kernel)

theorem link181 : Works (digits "20020201222121222212002122220122") (digits "20020200012202002020202020122121220") [true] 1 :=
  Field.single (by decide +kernel)

theorem link182 : Works (digits "20020200012202002020202020122121220") (digits "202121212120200212002122121212121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link183 : Works (digits "202121212120200212002122121212121") (digits "20021222120122020212122121221200020") [true] 1 :=
  Field.single (by decide +kernel)

theorem link184 : Works (digits "20021222120122020212122121221200020") (digits "20020202021220012201220121221212121") [false] 1 :=
  Field.single (by decide +kernel)

theorem link185 : Works (digits "20020202021220012201220121221212121") (digits "20020200020212212122001220122021220121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link186 : Works (digits "20020200020212212122001220122021220121") (digits "200202000121212012121202021212220212121200") [true] 1 :=
  Field.single (by decide +kernel)

theorem link187 : Works (digits "200202000121212012121202021212220212121200") (digits "2002020001220200202020202020212212002020200121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link188 : Works (digits "2002020001220200202020202020212212002020200121") (digits "2002020001220122121220202122202122001220122012121") [true] 1 :=
  Field.single (by decide +kernel)

theorem link189 : Works (digits "2002020001220122121220202122202122001220122012121") (digits "20020200012201221200202121212121220122012202122202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link190 : Works (digits "20020200012201221200202121212121220122012202122202") (digits "20212121212121212122220212122121220212220212221") [false] 1 :=
  Field.single (by decide +kernel)

theorem link191 : Works (digits "20212121212121212122220212122121220212220212221") (digits "200212221201220202120122012212121222020012120201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link192 : Works (digits "202121220122012202") (digits "12200020202020202") [false] 1 :=
  Field.single (by decide +kernel)

theorem link193 : Works (digits "12200020202020202") (digits "122222021201212121222") [true] 1 :=
  Field.single (by decide +kernel)

theorem link194 : Works (digits "122222021201212121222") (digits "12222202120122020202020202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link195 : Works (digits "12222202120122020202020202") (digits "12222202120122012201220201") [true] 1 :=
  Field.single (by decide +kernel)

theorem link196 : Works (digits "12222202120122012201220201") (digits "12222202120122001220122021221") [true] 1 :=
  Field.single (by decide +kernel)

theorem link197 : Works (digits "12222202120122001220122021221") (digits "12222202120122012220121212020021") [true] 1 :=
  Field.single (by decide +kernel)

theorem link198 : Works (digits "12222202120122012220121212020021") (digits "1222220212012200122012212020012202") [true] 1 :=
  Field.single (by decide +kernel)

theorem link199 : Works (digits "1222220212012200122012212020012202") (digits "200212200020201222220212012202120122020012201") [false] 0 :=
  Field.single (by decide +kernel)

end Rule30.Grid.Revisit.Visit.Write
