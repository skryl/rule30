import Rule30.Quad.GliderTableCuts

/-! All four input preparations for the transmission stage. -/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def carry0Plan : List Part :=
    [.cone 3 3,.cone 7 6,.cone 11 6,.cone 9 6,.cone 10 6,.cone 10 6,
     .cone 7 6,.cone 11 6,.cone 12 6,.cone 16 5]

theorem carry0Pass : Reach (carry false false) (joinZero) :=
  reach (l:=carry0Plan) (by decide +kernel) (by decide +kernel)

private def carry1Plan : List Part :=
    [.cone 3 3,.cone 8 7,.cone 13 9,.cone 10 5,.cone 7 6,.cone 8 5,
     .cone 12 5,.cone 8 6,.cone 8 6,.cone 8 6,.cone 10 5,
     .mask 20 8 2638 0x20150020200020000000,
     .cone 11 5,.cone 7 4,.cone 6 5,
     .mask 68 10 2511 0x50002000001010002023020020020000200000002011020002001110110200201100,
     .cone 6 4,.cone 11 4]

theorem carry1Pass : Reach (carry false true) (joinOne) :=
  reach (l:=carry1Plan) (by decide +kernel) (by decide +kernel)

private def carry2Plan : List Part :=
    [.cone 8 6,.cone 15 5,.cone 7 6,.cone 12 6,.cone 12 6,.cone 15 5,
     .cone 7 6,.cone 9 6,.cone 11 6]

theorem carry2Pass : Reach (carry true false) (joinZero) :=
  reach (l:=carry2Plan) (by decide +kernel) (by decide +kernel)

private def carry3Plan : List Part :=
    [.cone 8 6,.cone 10 6,.cone 12 5,.cone 7 6,.cone 12 5,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 15 5,.cone 8 6,.cone 9 6,.cone 7 6,
     .cone 9 6,.cone 17 5,.cone 7 6,.cone 9 6,.cone 9 6,.cone 8 6,
     .cone 7 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 9 5,.cone 9 6,
     .cone 8 6]

theorem carry3Pass : Reach (carry true true) (joinOne) :=
  reach (l:=carry3Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Table
