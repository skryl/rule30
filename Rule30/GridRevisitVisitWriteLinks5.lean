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

theorem link200 : Works (digits "200212200020201222220212012202120122020012201") (digits "200212200020201222020012200212002122121212120000") [true] 1 :=
  Field.single (by decide +kernel)

end Rule30.Grid.Revisit.Visit.Write
