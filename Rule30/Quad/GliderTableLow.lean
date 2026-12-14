import Rule30.Quad.GliderTableCuts

/-! Selection checks when the lower entry is zero. -/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def pick0Plan : List Part :=
    [.cone 10 6,.cone 12 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 7 6,
     .cone 9 6,.cone 7 6,.cone 7 6,.cone 7 6,.cone 7 6,.cone 9 5,
     .cone 8 6,.cone 10 5,.cone 7 6,.cone 8 6,.cone 8 6,.cone 11 6,
     .cone 7 6,.cone 10 6,.cone 11 7,.cone 9 6,.cone 7 5,.cone 8 6,
     .cone 7 6,.cone 8 5,.cone 7 6,.cone 8 6,.cone 9 5,.cone 7 6,
     .cone 12 5,.cone 7 6,.cone 7 6,.cone 8 6,.cone 8 6,.cone 11 5,
     .cone 7 6,.cone 8 5,.cone 7 6,.cone 10 6,.cone 7 6,.cone 9 6,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 6 6,.cone 7 6,
     .cone 11 5,.cone 7 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 14 5,
     .cone 9 6,.cone 13 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 18 5,.cone 17 5,.cone 9 6,
     .cone 7 6,.cone 11 6]

theorem pick0Pass : Reach (begin false false false) (lookupZero) :=
  reach (l:=pick0Plan) (by decide +kernel) (by decide +kernel)

private def pick1Plan : List Part :=
    [.cone 6 5,.cone 7 6,.cone 9 6,.cone 10 5,.cone 7 6,.cone 12 5,
     .cone 8 6,
     .mask 23 6 2687 0x30110202020002010102000,
     .cone 7 5,.cone 7 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 10 5,
     .cone 7 6,.cone 13 5,.cone 8 6,.cone 9 6,
     .mask 49 10 2515 0x6300200021102000000102000111020000002020000111011,
     .cone 9 5,.cone 7 6,.cone 9 6,
     .mask 42 9 2421 0x300200002002020200011000200002000020020000,
     .cone 6 5,.cone 9 5,.cone 7 6,.cone 9 6,.cone 11 4,.cone 7 5,
     .cone 13 9,.cone 12 8,.cone 7 5,.cone 6 5,.cone 9 4,.cone 8 6,
     .cone 8 7,.cone 8 6,.cone 10 6,.cone 6 6,.cone 8 6,.cone 10 8,
     .cone 6 5,.cone 9 5,.cone 11 5,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 10 5,.cone 9 6,.cone 13 5,.cone 8 6,.cone 9 5,.cone 12 5,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 6 6,.cone 10 5,.cone 12 5]

theorem pick1Pass : Reach (begin false false true) (lookupZero) :=
  reach (l:=pick1Plan) (by decide +kernel) (by decide +kernel)

private def pick2Plan : List Part :=
    [.cone 9 5,.cone 7 6,.cone 11 5,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 7 6,.cone 8 6,.cone 8 5,.cone 10 5,.cone 7 6,.cone 10 5,
     .cone 7 6,.cone 8 6,.cone 7 6,.cone 9 5,.cone 13 5,.cone 7 6,
     .cone 7 6,.cone 8 6,.cone 8 6,.cone 7 7,.cone 12 6,.cone 12 6,
     .cone 8 9,.cone 7 6,.cone 7 6,.cone 8 6,.cone 10 6,.cone 10 5,
     .cone 7 6,.cone 14 5,.cone 8 6,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 8 6,.cone 7 6,.cone 10 6,.cone 6 6,.cone 15 5,.cone 7 6,
     .cone 7 6,.cone 9 6,.cone 8 6,.cone 9 6,.cone 8 6,.cone 11 5,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 8 6,.cone 9 6,.cone 7 6,
     .cone 9 6,.cone 7 6,.cone 18 4,.cone 8 6,.cone 8 6,.cone 18 5,
     .cone 8 6,.cone 7 6,.cone 10 6,.cone 7 6,.cone 7 6,.cone 6 6,
     .cone 10 5,.cone 12 5]

theorem pick2Pass : Reach (begin false true false) (lookupZero) :=
  reach (l:=pick2Plan) (by decide +kernel) (by decide +kernel)

private def pick3Plan : List Part :=
    [.cone 6 5,.cone 7 6,.cone 9 6,.cone 13 5,.cone 8 6,.cone 8 6,
     .cone 15 5,.cone 8 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 9 6,.cone 10 6,.cone 10 6,.cone 12 5,.cone 7 6,.cone 10 6,
     .cone 8 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 10 6,
     .mask 20 6 2490 0x21110200002020200000,
     .cone 5 2,.cone 9 11,.cone 9 4,.cone 7 5,.cone 7 6,.cone 8 6,
     .cone 6 6,.cone 13 5,.cone 7 6,.cone 13 9,.cone 6 5,.cone 7 6,
     .cone 7 6,.cone 9 6,.cone 9 6,.cone 9 6,.cone 11 6,.cone 10 6,
     .cone 7 6,.cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 9 5,
     .cone 7 6,.cone 9 6,.cone 8 6,.cone 10 5,.cone 7 6,.cone 8 6,
     .cone 14 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 12 6,.cone 8 6,
     .cone 8 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 9 5,.cone 9 5,
     .cone 6 6,.cone 12 5,.cone 9 6,.cone 10 8,.cone 7 4,.cone 15 10,
     .cone 10 6,.cone 18 11,.cone 9 4,.cone 6 5,.cone 9 5]

theorem pick3Pass : Reach (begin false true true) (lookupOne) :=
  reach (l:=pick3Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Table
