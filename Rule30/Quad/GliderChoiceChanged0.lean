import Rule30.Quad.GliderChoiceWindow

/-! Kernel checks for the selected write and its use. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def changed0Plan : List Part :=
  [.cone 13 5,.cone 7 6,.cone 18 4,.cone 9 5,.cone 7 6,.cone 7 5,
     .cone 9 5,.cone 8 8,.cone 6 4,.cone 10 8,.cone 12 6,.cone 6 6,
     .cone 7 6,.cone 8 6,.cone 9 7,.cone 8 6,.cone 12 6,.cone 3 2,
     .cone 10 7,.cone 6 5,.cone 9 5,.cone 7 6,.cone 12 7,.cone 9 7,
     .cone 11 8,.cone 7 6,.cone 10 6,.cone 8 6,.cone 7 6,.cone 11 5,
     .cone 9 6,
     .mask 47 11 2322 0x35002002020000200000011002020200020200201110111,
     .cone 6 6,.cone 10 5,.cone 7 6,.cone 15 5,.cone 7 6,.cone 8 6,
     .cone 9 6,.cone 8 6,.cone 10 6,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 7 5,.cone 11 5,.cone 7 6,.cone 6 6,.cone 6 5,.cone 7 6,
     .cone 9 6,.cone 9 6,.cone 14 5,.cone 8 6,.cone 9 6,.cone 8 6,
     .cone 8 6,.cone 10 5,.cone 12 5]

theorem changed0Pass : Reach (erase false) (Table.lookupZero) :=
  reach (l:=changed0Plan) (by decide +kernel) (by decide +kernel)

private def forced0Plan : List Part :=
  [.cone 15 4,.cone 12 5,.cone 7 6,.cone 12 5,.cone 10 5,.cone 12 5,
     .mask 73 10 2546 0x3402000000020101020011000011130202000011102002000000001011110100100110020,
     .cone 10 6,.cone 10 7,.cone 7 6,.cone 8 6,.cone 6 6,.cone 9 5,
     .cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,.cone 10 8,.cone 10 7,
     .cone 14 10,.cone 4 4,.cone 8 9,.cone 7 6,.cone 6 6,.cone 7 6,
     .cone 14 5,.cone 7 6,.cone 6 5,.cone 7 6,.cone 7 6,.cone 9 5,
     .cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,.cone 7 6,.cone 10 6,
     .cone 11 6,.cone 12 6,.cone 7 6,.cone 8 6,.cone 9 6,.cone 7 6,
     .cone 7 6,.cone 9 6,.cone 15 5,.cone 9 6,.cone 7 6,.cone 9 6,
     .cone 7 6,.cone 11 6,.cone 8 6,.cone 12 6,
     .mask 52 6 1956 0x1110200200020001100202000011110200020230010102000000,
     .cone 1 0,
     .mask 44 7 1897 0x20200020200200204300200200202000000020020000,
     .cone 7 6]

theorem forced0Pass : Reach (trigger false) (Table.lookupOne) :=
  reach (l:=forced0Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
