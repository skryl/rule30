import Rule30.Quad.GliderTableCuts

/-! Middle sections of the two instructions, with one path for each answer. -/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def joinZeroPlan : List Part :=
    [.cone 15 5,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 6 6,
     .cone 13 5,.cone 7 6,.cone 12 6,.cone 9 6,.cone 10 8,.cone 7 4,
     .cone 15 10,.cone 10 6,.cone 18 11,.cone 10 6,.cone 7 6,.cone 11 7,
     .cone 6 6,.cone 8 6,.cone 9 6,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 9 6,.cone 7 6,.cone 12 7,.cone 11 6,.cone 7 6,.cone 10 6,
     .cone 8 8,.cone 8 6,.cone 8 5,.cone 8 8,.cone 7 4,.cone 8 6,
     .cone 10 6,.cone 8 6,.cone 7 6,.cone 7 6,.cone 10 6,.cone 11 6,
     .cone 8 6,.cone 8 6,.cone 12 6,.cone 8 7,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 9 6,.cone 7 7,.cone 7 6,.cone 10 6,.cone 9 6,
     .cone 6 5,.cone 8 5,.cone 7 6,.cone 8 5,.cone 8 5,.cone 8 6,
     .cone 6 4,.cone 10 7,.cone 6 5,.cone 10 10,.cone 9 6,.cone 12 6,
     .cone 10 8,.cone 9 6,.cone 7 6,.cone 11 6,.cone 7 6,
     .mask 22 10 1792 0x3501102000000010200000,
     .cone 7 6,.cone 7 6,.cone 14 5,.cone 8 6,.cone 9 6,.cone 8 6,
     .cone 9 6,.cone 7 6,.cone 7 6,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 7 6,.cone 14 5,.cone 9 6,.cone 7 6,.cone 8 6,.cone 11 5,
     .cone 8 6,.cone 11 6,.cone 6 6,.cone 7 5,.cone 8 8,.cone 8 6,
     .cone 7 6,.cone 15 5,.cone 9 6,.cone 7 6,.cone 8 6,.cone 11 6,
     .cone 7 7,
     .mask 53 7 1371 0x20202301102020000002020010200020000020230020000002000,
     .cone 3 2,
     .mask 35 11 1324 0x30102011102020200002011020200202000,
     .cone 7 6,.cone 8 5,.cone 7 6,.cone 12 5]

theorem joinZeroPass : Reach (joinZero) (endZero) :=
  reach (l:=joinZeroPlan) (by decide +kernel) (by decide +kernel)

private def joinOnePlan : List Part :=
    [.mask 54 10 2413 0x201110200025000200002020001102000200202010100200010100,
     .cone 5 4,.cone 8 6,.cone 7 6,.cone 7 6,.cone 7 5,.cone 7 5,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 7 6,
     .mask 75 11 2230 0x302002304020010202020202020102000010002020020000111020020000102011100011000,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 8 5,.cone 10 8,.cone 7 5,
     .cone 10 5,.cone 7 6,.cone 10 5,.cone 10 5,.cone 10 7,.cone 7 6,
     .cone 8 5,.cone 7 6,.cone 6 5,.cone 7 6,.cone 9 6,.cone 7 6,
     .cone 8 6,.cone 8 5,.cone 8 6,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 9 6,.cone 9 5,.cone 8 9,.cone 6 5,.cone 7 5,.cone 7 5,
     .cone 7 5,.cone 7 6,
     .mask 16 6 1896 0x2111111010201111,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 9 5,
     .cone 7 6,.cone 8 5,.cone 12 5,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 10 5,
     .mask 15 6 1726 0x302001002001111,
     .cone 7 6,.cone 8 6,.cone 15 5,.cone 9 6,.cone 7 6,.cone 10 6,
     .cone 10 7,.cone 7 6,.cone 8 6,.cone 10 5,.cone 10 5,.cone 7 6,
     .cone 10 5,.cone 12 5,.cone 9 6,.cone 8 9,.cone 3 2,.cone 10 9,
     .cone 9 11,.cone 4 4,.cone 10 6,.cone 9 6,.cone 10 5,.cone 8 6,
     .cone 7 6,.cone 11 6,.cone 10 6,.cone 7 7,.cone 7 6,.cone 8 6,
     .cone 9 6,.cone 7 6,.cone 18 5,.cone 9 6,.cone 7 6,.cone 12 5]

theorem joinOnePass : Reach (joinOne) (endOne) :=
  reach (l:=joinOnePlan) (by decide +kernel) (by decide +kernel)

private def lookupZeroPlan : List Part :=
    [.cone 5 4,.cone 12 8,.cone 4 2,.cone 8 9,.cone 7 6,.cone 11 6,
     .cone 8 8,.cone 9 5,.cone 8 6,.cone 7 6,.cone 10 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 8 6,.cone 12 6,.cone 8 6,.cone 6 6,
     .cone 13 5,.cone 7 6,.cone 12 6,.cone 9 6,.cone 10 8,.cone 7 4,
     .cone 15 10,.cone 10 6,.cone 18 11,.cone 10 6,.cone 7 6,.cone 11 7,
     .cone 6 6,.cone 8 6,.cone 9 6,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 9 6,.cone 7 6,.cone 12 7,.cone 11 6,.cone 7 6,.cone 10 6,
     .cone 8 8,.cone 8 6,.cone 8 5,.cone 8 8,.cone 7 4,.cone 8 6,
     .cone 10 6,.cone 8 6,.cone 7 6,.cone 7 6,.cone 12 5,.cone 9 6,
     .cone 8 6,.cone 8 6,.cone 12 5,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 8 6,.cone 10 5]

theorem lookupZeroPass : Reach (lookupZero) (endZero) :=
  reach (l:=lookupZeroPlan) (by decide +kernel) (by decide +kernel)

private def lookupOnePlan : List Part :=
    [.cone 8 4,
     .mask 50 9 1807 0x20020204020002020200020002020020000202002011020020,
     .cone 6 5,.cone 7 5,
     .mask 20 8 1766 0x23020020010200010200,
     .cone 5 4,
     .mask 24 7 1729 0x402020000230200020000000,
     .cone 3 2,.cone 9 6,.cone 5 4,.cone 11 9,.cone 3 2,.cone 12 9,
     .cone 7 5,.cone 11 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 12 6,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 7 6,
     .mask 75 11 1465 0x302002304020010202020202020102000010002020020000111020020000102011100011000,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 8 5,.cone 10 8,.cone 7 5,
     .cone 10 5,.cone 7 6,.cone 10 5,.cone 10 5,.cone 10 7,.cone 6 5,
     .cone 7 5,.cone 7 5,.cone 7 6,.cone 9 5]

theorem lookupOnePass : Reach (lookupOne) (endOne) :=
  reach (l:=lookupOnePlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Table
