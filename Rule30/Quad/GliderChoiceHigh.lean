import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def meter1EndPlan : List Part :=
  [.cone 7 6,.cone 7 6,.cone 9 6,.cone 9 6,.cone 13 5,.cone 11 9,
     .cone 10 7,.cone 13 10,.cone 8 4,.cone 13 11,.cone 8 5,.cone 12 5,
     .cone 7 6,.cone 9 5,.cone 8 6,.cone 8 6,.cone 13 5,.cone 9 6,
     .mask 16 6 1537 0x3111111001110011,
     .cone 2 1,
     .mask 14 6 1519 0x40200102002020,
     .cone 8 6,.cone 8 6,.cone 8 6,.cone 8 8,.cone 8 6,.cone 7 6,
     .cone 10 6,.cone 7 6,.cone 7 6,.cone 10 6,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 12 6,.cone 7 6,.cone 12 5,.cone 9 6,
     .cone 8 6,.cone 7 6,.cone 10 6,.cone 15 5,.cone 7 6,.cone 14 5,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 11 5,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 11 7,.cone 9 7,.cone 10 5,.cone 7 6,.cone 7 6,
     .cone 9 6,.cone 8 6,.cone 10 6,.cone 8 6,.cone 15 5,.cone 7 6,
     .cone 10 6,.cone 9 6,.cone 7 6,.cone 9 6,.cone 9 6,.cone 8 6,
     .cone 6 5,.cone 6 6,.cone 11 5,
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

theorem meter1EndPass : Reach (half 3) (output 3) :=
  reach (l:=meter1EndPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
