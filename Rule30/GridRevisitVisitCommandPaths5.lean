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

theorem stage160 : Works (digits "1220212212002020212201") (digits "12221212222012201212120021") [true] 1 := by
  apply Field.single
  decide +kernel

theorem stage161 : Works (digits "12221212222012201212120021") (digits "2002122000202020122000012120021221201") [false] 0 := by
  apply Field.single
  decide +kernel

theorem stage162 : Works (digits "2002122000202020122000012120021221201") (digits "20021220002020122212002122202122020202122") [true] 1 := by
  apply Field.single
  decide +kernel

end Rule30.Grid.Revisit.Visit.Command
