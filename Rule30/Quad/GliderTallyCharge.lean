import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def chargePlan : List Part :=
    [.cone 10 5,.cone 8 6,.cone 7 6,.cone 10 5,.cone 15 5,.cone 7 6,
     .cone 7 6,.cone 13 5,.cone 10 5,.cone 7 6,.cone 7 6,.cone 12 5,
     .cone 7 6,.cone 12 5,.cone 7 6,.cone 9 6,.cone 10 6,.cone 7 6,
     .cone 8 6,.cone 10 5,.cone 8 6,.cone 9 6,.cone 8 6,.cone 9 6,
     .cone 9 6,.cone 10 6,.cone 8 6,.cone 12 6,.cone 7 6,.cone 8 5,
     .cone 8 6,.cone 9 6,.cone 6 6,.cone 7 6,.cone 8 6,.cone 10 6,
     .cone 7 6,.cone 9 9,.cone 8 6,.cone 8 6,.cone 9 6,.cone 7 6,
     .cone 15 5,.cone 7 6,.cone 11 5,.cone 8 6,.cone 7 6,.cone 13 5,
     .cone 7 6,.cone 10 5,.cone 8 6,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 9 6,.cone 13 5,.cone 7 6,.cone 8 6,.cone 15 5,.cone 9 6,
     .cone 9 6,.cone 9 6,.cone 7 6,.cone 11 6,.cone 7 6,.cone 8 6,
     .cone 8 6,.cone 9 6,.cone 7 6,.cone 9 6,.cone 12 5,.cone 7 6,
     .cone 9 5,.cone 8 5,
     .mask 19 6 1644 0x2400200010200202000,
     .cone 10 6,.cone 11 6,.cone 9 6,.cone 8 6,.cone 11 6,.cone 6 4,
     .cone 8 8,.cone 7 6,.cone 8 6,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 10 6,.cone 10 5,.cone 8 6,.cone 6 6,.cone 8 6,.cone 11 5,
     .cone 7 6,.cone 14 5,.cone 7 6,.cone 15 5,.cone 8 6,.cone 11 6,
     .cone 7 6,.cone 7 6,.cone 10 5,.cone 7 6,.cone 8 6,.cone 6 6,
     .cone 11 5,.cone 7 6,.cone 7 6,.cone 10 7,.cone 7 6,.cone 7 6,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 12 5,.cone 7 6,.cone 10 5,
     .cone 7 5,.cone 11 7,.cone 8 6,.cone 9 6,.cone 9 5,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 8 6,.cone 10 6,.cone 14 5,.cone 7 6,
     .cone 8 6,.cone 6 6,.cone 6 5,.cone 8 6,.cone 8 9,.cone 10 7,
     .mask 19 7 947 0x2110102020000020000,
     .cone 7 6,.cone 10 5,.cone 8 6,.cone 8 6,.cone 7 6,.cone 8 6,
     .mask 21 6 859 0x302020020002000200200,
     .cone 7 6,
     .mask 23 6 818 0x50002000101002000000200,
     .cone 7 6,.cone 10 6,.cone 10 6,.cone 8 6,.cone 9 5,.cone 7 6,
     .cone 8 9,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 7 5,
     .cone 5 5,.cone 6 5,.cone 12 9,.cone 5 4,.cone 13 9,.cone 7 5,
     .cone 13 9,.cone 2 2,.cone 9 7,.cone 5 4,.cone 7 4,.cone 15 9,
     .cone 7 5,.cone 8 6,.cone 12 6,.cone 8 6,.cone 13 5,.cone 7 6,
     .cone 8 6,.cone 11 6,.cone 9 6,.cone 11 5,.cone 7 6,.cone 7 6,
     .cone 7 6,.cone 9 6,.cone 7 6,.cone 10 6,.cone 18 5,.cone 8 6,
     .cone 9 6,.cone 11 6,.cone 7 6,.cone 8 6,.cone 9 6,.cone 12 6,
     .cone 7 6,.cone 9 6,.cone 18 5,.cone 8 6,.cone 10 6,.cone 8 6,
     .cone 7 6,.cone 6 6,.cone 10 5,.cone 14 9,.cone 10 8,.cone 7 6,
     .cone 8 6,.cone 8 5,.cone 9 5,.cone 6 5,.cone 13 5]

theorem chargePass : Reach (alter .spend true 2435) (exitAt true 1886) :=
  reach (l:=chargePlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
