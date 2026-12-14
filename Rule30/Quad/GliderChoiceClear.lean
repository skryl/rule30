import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def driver0EndPlan : List Part :=
  [.cone 9 4,.cone 6 5,.cone 11 5,.cone 8 6,.cone 6 6,.cone 9 6,
     .cone 9 7,.cone 8 5,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,
     .cone 10 6,
     .mask 28 6 1508 0x3011020000020011011011000200,
     .cone 12 6,.cone 8 7,.cone 9 6,.cone 10 8,.cone 10 7,.cone 14 10,
     .cone 4 4,.cone 8 9,.cone 7 6,.cone 6 6,.cone 7 6,.cone 14 5,
     .cone 7 6,.cone 6 5,.cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,
     .cone 12 6,.cone 3 2,.cone 10 7,.cone 6 5,.cone 9 5,.cone 6 5,
     .cone 8 5,.cone 7 6,.cone 7 6,.cone 9 6,.cone 7 5,.cone 7 6,
     .cone 8 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 7 6,.cone 9 6,
     .cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 9 5,.cone 7 6,
     .cone 8 5,.cone 12 5,.cone 7 6,.cone 7 6,.cone 8 6,.cone 10 5,
     .mask 15 6 974 0x302001002001111,
     .cone 7 6,.cone 8 6,.cone 15 5,.cone 9 6,.cone 7 6,.cone 10 6,
     .cone 10 7,.cone 7 6,.cone 8 6,.cone 10 5,.cone 10 5,.cone 7 6,
     .cone 10 5,.cone 12 5,.cone 9 6,.cone 8 9,.cone 3 2,.cone 10 9,
     .cone 9 11,.cone 4 4,.cone 9 5,.cone 8 6,.cone 9 6,.cone 10 5,
     .cone 7 6,.cone 10 6,.cone 6 5,.cone 9 6,.cone 6 6,.cone 7 7,
     .cone 7 6,.cone 6 6,.cone 15 5,.cone 8 6,.cone 6 6,.cone 7 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,
     .cone 6 5,.cone 9 5,.cone 6 5,.cone 8 5,.cone 7 6,.cone 7 6,
     .cone 9 6,.cone 7 5,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,
     .cone 15 11,.cone 9 5,.cone 7 6,.cone 9 5,.cone 11 8,.cone 8 5,
     .cone 8 6,.cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 9 5,.cone 9 5,.cone 12 5,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 11 5,.cone 6 6,
     .cone 10 5,.cone 9 6]

theorem driver0EndPass : Reach (merge 0) (output 0) :=
  reach (l:=driver0EndPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
