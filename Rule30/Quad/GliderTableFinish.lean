import Rule30.Quad.GliderTableCuts

/-! Shared final sections after the two possible responses have separated. -/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def endZeroPlan : List Part :=
    [.cone 1 1,.cone 11 10,.cone 6 4,.cone 6 5,.cone 14 9,.cone 8 5,
     .cone 7 5,.cone 8 5,.cone 6 5,.cone 7 6,.cone 10 8,.cone 10 6,
     .cone 8 9,.cone 10 10,.cone 9 6,.cone 12 6,.cone 10 8,.cone 9 6,
     .cone 7 6,.cone 11 6,.cone 7 6,
     .mask 29 10 1022 0x30202023501102000000010200000,
     .cone 2 2,.cone 13 9,.cone 8 6,.cone 8 6,.cone 9 6,.cone 7 6,
     .cone 7 7,.cone 11 5,
     .mask 57 7 867 0x601100110101102002020001102020000200202000200001101111111,
     .cone 7 3,.cone 6 5,
     .mask 21 6 821 0x302020001020020000200,
     .cone 7 6,.cone 9 7,.cone 5 5,.cone 7 6,.cone 7 5,.cone 7 6,
     .cone 12 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,
     .cone 7 6,.cone 9 5,.cone 5 5,.cone 8 6,.cone 8 6,.cone 8 6,
     .cone 9 9,.cone 7 6,.cone 7 6,.cone 8 5,.cone 7 5,.cone 9 5,
     .cone 9 6,.cone 11 5,.cone 10 7,.cone 4 4,.cone 8 9,.cone 6 4,
     .mask 22 9 507 0x4301111020202000020000,
     .cone 7 6,.cone 9 6,.cone 8 6,.cone 7 6,.cone 14 5,.cone 8 6,
     .cone 7 6,.cone 12 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 8 6,
     .cone 8 6,.cone 10 6,.cone 8 6,.cone 8 6,.cone 4 4,.cone 7 6,
     .cone 8 6,
     .mask 30 6 271 0x202111100110002020202000202020,
     .cone 8 6,.cone 13 6,.cone 10 6,.cone 7 6,.cone 10 6,.cone 10 6,
     .cone 9 6,.cone 12 6,.cone 8 8,.cone 10 5,.cone 7 6,.cone 7 6,
     .cone 11 5,.cone 7 6,.cone 13 5,.cone 6 6,.cone 10 5,.cone 11 5]

theorem endZeroPass : Reach (endZero) (goal false) :=
  reach (l:=endZeroPlan) (by decide +kernel) (by decide +kernel)

private def endOnePlan : List Part :=
    [.cone 9 5,.cone 7 6,.cone 7 6,.cone 6 5,.cone 10 9,.cone 8 6,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 9 5,.cone 8 9,.cone 6 5,
     .cone 7 5,.cone 7 5,.cone 7 5,.cone 7 6,
     .mask 16 6 1131 0x2111111010201111,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 9 5,
     .cone 7 6,.cone 9 5,.cone 11 8,.cone 8 5,.cone 8 6,.cone 7 6,
     .cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 7 5,.cone 7 6,
     .cone 7 6,.cone 10 5,.cone 12 5,.cone 7 6,.cone 9 6,.cone 7 6,
     .cone 10 5,.cone 7 6,.cone 10 5,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 13 5,.cone 7 6,.cone 14 5,.cone 8 6,.cone 9 6,.cone 8 6,
     .cone 9 6,.cone 7 6,.cone 7 6,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 7 6,.cone 14 5,.cone 9 6,.cone 7 6,.cone 8 6,.cone 11 5,
     .cone 8 6,.cone 11 6,.cone 6 6,.cone 7 5,.cone 8 8,.cone 8 5,
     .mask 45 7 460 0x302002020010001011102000000020202002001110111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 8 6,.cone 10 6,.cone 8 9,
     .cone 10 10,.cone 9 6,.cone 12 6,.cone 10 8,.cone 9 6,.cone 7 6,
     .cone 11 6,.cone 7 6,
     .mask 29 10 270 0x30202023501102000000010200000,
     .cone 9 6,.cone 8 6,.cone 12 5,.cone 9 6,.cone 8 6,.cone 7 6,
     .cone 7 7,.cone 7 6,.cone 9 5,.cone 7 6,.cone 14 5,.cone 7 6,
     .cone 7 6,.cone 12 7,.cone 9 5,.cone 14 5,.cone 8 6,.cone 7 6,
     .cone 8 5]

theorem endOnePass : Reach (endOne) (goal true) :=
  reach (l:=endOnePlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Table
