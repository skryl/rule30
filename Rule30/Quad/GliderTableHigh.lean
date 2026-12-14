import Rule30.Quad.GliderTableCuts

/-! Selection checks when the lower entry is one. -/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def pick4Plan : List Part :=
    [.cone 9 6,.cone 10 5,.cone 8 6,.cone 7 6,.cone 14 5,.cone 7 6,
     .cone 9 6,.cone 7 6,.cone 7 6,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 7 6,.cone 14 5,.cone 9 6,.cone 7 6,.cone 8 6,.cone 11 5,
     .cone 8 6,.cone 11 6,.cone 6 6,.cone 7 5,.cone 8 8,.cone 8 5,
     .cone 6 5,.cone 7 5,.cone 12 5,.cone 10 5,.cone 13 11,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 8 5,.cone 10 8,.cone 7 5,
     .cone 10 5,.cone 7 6,.cone 10 5,.cone 10 5,.cone 10 7,.cone 7 6,
     .cone 8 5,.cone 7 6,.cone 6 5,.cone 7 6,.cone 9 6,.cone 7 6,
     .cone 8 6,.cone 8 5,.cone 14 5,.cone 8 8,.cone 7 6,.cone 11 6,
     .cone 8 8,.cone 9 5,.cone 8 6,.cone 7 6,.cone 10 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 8 6,.cone 12 6,.cone 8 6,.cone 6 6,
     .cone 13 5,.cone 7 6,.cone 12 6,.cone 9 6,.cone 10 8,.cone 7 4,
     .cone 15 10,.cone 10 6,.cone 18 11,.cone 9 4,.cone 6 5,.cone 9 5]

theorem pick4Pass : Reach (begin true false false) (lookupOne) :=
  reach (l:=pick4Plan) (by decide +kernel) (by decide +kernel)

private def pick5Plan : List Part :=
    [.cone 8 7,.cone 8 6,.cone 9 6,.cone 13 5,.cone 7 6,.cone 8 6,
     .cone 13 5,.cone 7 6,.cone 9 6,.cone 11 7,.cone 3 2,
     .mask 21 8 2637 0x211002002000202002000,
     .cone 8 4,.cone 11 8,.cone 7 6,.cone 8 9,.cone 9 6,.cone 12 6,
     .cone 8 6,.cone 8 6,.cone 10 6,.cone 6 6,.cone 7 5,.cone 9 5,
     .cone 9 5,.cone 8 6,.cone 8 7,.cone 8 6,
     .mask 19 6 2436 0x5020000101010020000,
     .cone 7 6,.cone 11 6,.cone 7 6,.cone 9 6,.cone 12 5,.cone 7 6,
     .cone 8 6,.cone 8 6,.cone 12 5,.cone 7 6,.cone 10 5,.cone 7 6,
     .cone 11 5,.cone 9 6,.cone 7 6,.cone 8 6,.cone 10 6,.cone 8 6,
     .cone 11 5,.cone 9 6,.cone 9 6,.cone 7 6,.cone 13 5,.cone 7 6,
     .cone 7 6,.cone 7 6,.cone 10 6,.cone 9 6,.cone 10 6,.cone 8 5,
     .cone 8 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 10 5,.cone 12 5]

theorem pick5Pass : Reach (begin true false true) (lookupZero) :=
  reach (l:=pick5Plan) (by decide +kernel) (by decide +kernel)

private def pick6Plan : List Part :=
    [.cone 3 3,.cone 8 7,.cone 13 9,.cone 2 2,.cone 15 10,.cone 6 5,
     .cone 7 5,.cone 7 5,
     .mask 63 10 2635 0x240200020020200202002002000010202023002000111020002011102000000,
     .cone 2 1,
     .mask 43 10 2580 0x5020011100020014001020202000001020020202001,
     .cone 5 5,.cone 7 5,.cone 6 6,.cone 10 6,.cone 7 6,
     .mask 30 6 2499 0x301102002000202002000202020000,
     .cone 7 7,.cone 8 6,.cone 10 6,.cone 10 6,
     .mask 23 6 2424 0x30020020201010102002000,
     .cone 11 6,.cone 7 7,.cone 8 6,.cone 7 6,.cone 7 5,.cone 9 6,
     .cone 8 7,.cone 9 6,.cone 9 6,.cone 12 6,.cone 9 6,.cone 7 6,
     .cone 8 6,.cone 11 6,.cone 9 6,.cone 9 6,.cone 9 6,.cone 7 6,
     .cone 6 6,.cone 7 6,.cone 13 5,.cone 8 6,.cone 7 6,.cone 18 5,
     .cone 8 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 10 6,.cone 8 6,
     .cone 9 6,.cone 12 5,
     .mask 17 6 2020 0x30102002020000020,
     .cone 8 5,.cone 12 5,.cone 7 6,.cone 10 5,.cone 8 6,.cone 8 6,
     .cone 7 6,.cone 8 6,.cone 11 5,.cone 14 5]

theorem pick6Pass : Reach (begin true true false) (lookupOne) :=
  reach (l:=pick6Plan) (by decide +kernel) (by decide +kernel)

private def pick7Plan : List Part :=
    [.cone 6 5,.cone 7 6,.cone 9 6,.cone 10 6,.cone 12 6,.cone 7 6,
     .mask 30 7 2684 0x300200020200020010200002000000,
     .cone 8 6,.cone 10 6,.cone 12 10,.cone 14 5,.cone 7 6,.cone 7 6,
     .cone 9 5,.cone 6 5,.cone 8 6,.cone 7 6,.cone 10 5,.cone 8 6,
     .cone 9 6,.cone 7 6,.cone 12 5,.cone 7 6,.cone 8 6,.cone 13 11,
     .cone 7 6,.cone 12 6,.cone 8 7,.cone 15 6,
     .mask 22 6 2386 0x3020001111001110102020,
     .cone 9 7,.cone 6 4,
     .mask 33 6 2324 0x230200200020200000110020020200200,
     .cone 4 4,.cone 17 11,.cone 12 5,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 13 5,.cone 11 11,.cone 10 6,
     .mask 58 8 2118 0x2002000111102002020202000000200000200110020001110200200200,
     .cone 7 5,.cone 8 5,.cone 7 5,.cone 7 6,.cone 10 5,.cone 14 11,
     .cone 9 4,.cone 7 5,
     .mask 43 12 1973 0x3502020230110020000000102000200000200201110,
     .cone 5 5,.cone 6 4,.cone 10 8,.cone 5 4,
     .mask 27 9 1905 0x301100200111020020100002000,
     .cone 7 6,.cone 11 6]

theorem pick7Pass : Reach (begin true true true) (lookupOne) :=
  reach (l:=pick7Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Table
