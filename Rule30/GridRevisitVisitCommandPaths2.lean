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

theorem stage64 : Works (digits "200212200020202021220021") (digits "20021220002020122212121212120") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage65 : Works (digits "20021220002020122212121212120") (digits "2002122000202012220201220121221") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage66 : Works (digits "2002122000202012220201220121221") (digits "20020201222121222212002122220") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage67 : Works (digits "20020201222121222212002122220") (digits "202121212201212120021221200") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage68 : Works (digits "202121212201212120021221200") (digits "12202122120020202021212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage69 : Works (digits "12202122120020202021212121") (digits "2002122000202020212200121212121212002") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage70 : Works (digits "2002122000202020212200121212121212002") (digits "20021220002020122212121212020202021202") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage71 : Works (digits "20021220002020122212121212020202021202") (digits "200212200020201222020122012122012212002") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage72 : Works (digits "200212200020201222020122012122012212002") (digits "20021220002020122202001212020212012121212") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage73 : Works (digits "20021220002020122212121") (digits "20021220002020122202012201") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage74 : Works (digits "20021220002020122202012201") (digits "200202012221212222120021") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage75 : Works (digits "200202012221212222120021") (digits "202121212201212120021") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage76 : Works (digits "202121212201212120021") (digits "12202122120020202021") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage77 : Works (digits "12202122120020202021") (digits "1222121222201220121212121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage78 : Works (digits "1222121222201220121212121") (digits "12221212212020012201222220") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage79 : Works (digits "12221212212020012201222220") (digits "12221212212020020202012221") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage80 : Works (digits "12221212212020020202012221") (digits "122212122120200202121212121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage81 : Works (digits "122212122120200202121212121") (digits "1222121221202002021212200121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage82 : Works (digits "1222121221202002021212200121") (digits "20021220002020201220002122120122012122012") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage83 : Works (digits "12221212212020020") (digits "200212200020202012200021221") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage84 : Works (digits "200212200020202012200021221") (digits "200212200020201222120021222121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage85 : Works (digits "200212200020201222120021222121") (digits "20020201222121222012121212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage86 : Works (digits "20020201222121222012121212121") (digits "2021212122012120200202020202") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage87 : Works (digits "2021212122012120200202020202") (digits "122021221200202021220121221") [false] 1 := by
  apply Field.single
  decide +kernel

theorem stage88 : Works (digits "122021221200202021220121221") (digits "1222121222201220121212002121") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage89 : Works (digits "1222121222201220121212002121") (digits "122212122120200122012222201222") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage90 : Works (digits "122212122120200122012222201222") (digits "20021220002020201220002122120021221201212") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage91 : Works (digits "12221212222012120200121") (digits "1222121221202001220002") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage92 : Works (digits "1222121221202001220002") (digits "200212200020202012200021221212121") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage93 : Works (digits "200212200020202012200021221212121") (digits "20021220002020122212002122212122201") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage94 : Works (digits "20021220002020122212002122212122201") (digits "2002122000202012220201220121221212122") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage95 : Works (digits "2002122000202012220201220121221212122") (digits "20021220002020122202001212020212122120200") [true] 1 := by
  apply Field.single
  decide +kernel

end Rule30.Grid.Revisit.Visit.Command
