import Rule30.Quad.GliderChoiceWindow

/-! Kernel checks for the selected write and its use. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def changed1Plan : List Part :=
  [.cone 12 5,.cone 8 6,.cone 7 6,.cone 10 6,.cone 8 6,.cone 17 5,
     .mask 83 11 2557 0x30200200020011130202002023010002020002011111131111111010200020020000102001002000000,
     .cone 7 6,.cone 9 6,.cone 9 6,.cone 7 6,.cone 12 6,.cone 9 6,
     .cone 9 6,.cone 8 6,.cone 12 5,.cone 7 6,.cone 7 6,.cone 7 6,
     .cone 8 5,.cone 10 8,.cone 7 5,.cone 10 5,.cone 7 6,.cone 10 5,
     .cone 10 5,.cone 10 7,.cone 7 6,.cone 8 5,.cone 7 6,.cone 6 5,
     .cone 7 6,.cone 9 6,.cone 7 6,.cone 8 6,.cone 8 5,.cone 14 5,
     .cone 8 8,.cone 7 6,.cone 11 6,.cone 8 8,.cone 9 5,.cone 8 6,
     .cone 7 6,.cone 10 6,.cone 9 6,.cone 10 6,.cone 7 6,.cone 8 6,
     .cone 12 6,.cone 8 6,.cone 6 6,.cone 13 5,.cone 7 6,.cone 12 6,
     .cone 9 6,.cone 10 8,.cone 7 4,.cone 15 10,.cone 10 6,.cone 18 11,
     .cone 9 4,.cone 6 5,.cone 9 5]

theorem changed1Pass : Reach (erase true) (Table.lookupOne) :=
  reach (l:=changed1Plan) (by decide +kernel) (by decide +kernel)

private def forced1Plan : List Part :=
  [.cone 14 5,.cone 9 6,.cone 8 6,.cone 11 6,.cone 9 6,.cone 10 6,
     .cone 8 6,.cone 7 6,.cone 12 6,.cone 12 6,.cone 8 6,.cone 7 6,
     .cone 7 6,.cone 12 5,.cone 8 6,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 11 5,.cone 15 5,.cone 8 6,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 10 5,.cone 7 6,.cone 15 5,.cone 15 5,.cone 7 6,.cone 8 6,
     .cone 7 6,.cone 6 6,.cone 15 5,.cone 8 6,.cone 7 6,.cone 12 6,
     .cone 8 6,.cone 9 6,.cone 10 6,.cone 10 6,.cone 8 6,.cone 11 6,
     .cone 9 6,.cone 9 6,.cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,
     .cone 7 6,.cone 10 6,.cone 9 6,.cone 10 6,.cone 8 5,.cone 8 6,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 10 5,.cone 12 5]

theorem forced1Pass : Reach (trigger true) (Table.lookupZero) :=
  reach (l:=forced1Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
