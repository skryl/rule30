import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def meter0EndPlan : List Part :=
  [.cone 6 5,.cone 8 5,.cone 9 6,.cone 11 5,.cone 7 6,.cone 8 6,
     .cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,.cone 9 6,
     .mask 27 7 2006 0x302011101020020200000200200,
     .cone 9 6,.cone 9 6,.cone 7 6,.cone 7 5,.cone 10 6,.cone 9 6,
     .cone 9 6,
     .mask 33 8 1885 0x211301020200011010020110200102000,
     .cone 1 0,
     .mask 38 6 1832 0x30200110200002020002020202000020002000,
     .cone 12 5,.cone 9 5,.cone 7 6,.cone 12 6,.cone 7 6,.cone 7 6,
     .cone 7 6,.cone 8 6,.cone 10 6,.cone 8 5,.cone 9 6,
     .mask 47 8 1640 0x21110111020110202000200000200020000002020200111,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 7 4,.cone 7 5,.cone 11 8,
     .cone 7 6,.cone 8 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 7 6,
     .cone 8 5,.cone 11 5,.cone 7 6,.cone 13 5,.cone 7 6,.cone 8 6,
     .cone 7 6,.cone 9 6,.cone 12 5,.cone 7 6,.cone 7 6,.cone 7 6,
     .cone 6 6,.cone 15 5,.cone 8 6,.cone 6 6,.cone 7 6,.cone 7 6,
     .cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,.cone 6 5,
     .cone 9 5,.cone 6 5,.cone 8 5,.cone 7 6,.cone 7 6,.cone 9 6,
     .cone 7 5,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,.cone 10 6,
     .cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,
     .cone 9 5,.cone 7 6,.cone 9 5,.cone 11 8,.cone 8 5,.cone 8 6,
     .cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 7 5,
     .cone 7 6,.cone 7 6,.cone 10 5,.cone 12 5,.cone 7 6,.cone 9 6,
     .cone 7 6,.cone 10 5,.cone 7 6,.cone 10 5,.cone 7 6,.cone 8 6,
     .cone 7 6,.cone 13 5,.cone 7 6,.cone 14 5,.cone 8 6,.cone 9 6,
     .cone 8 6,.cone 9 6,.cone 7 6,.cone 7 6,.cone 8 6,.cone 8 6,
     .cone 7 6,.cone 7 6,.cone 14 5,.cone 9 6,.cone 7 6,.cone 8 6,
     .cone 11 5,.cone 8 6,.cone 11 6,.cone 6 6,.cone 7 5,.cone 8 8,
     .cone 8 5,
     .mask 45 7 460 0x302002020010001011102000000020202002001110111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 8 6,.cone 10 6,.cone 8 9,
     .cone 10 10,.cone 9 6,.cone 12 6,.cone 10 8,.cone 9 6,.cone 7 6,
     .cone 11 6,.cone 7 6,
     .mask 29 10 270 0x30202023501102000000010200000,
     .cone 9 6,.cone 8 6,.cone 12 5,.cone 9 6,.cone 8 6,.cone 7 6,
     .cone 7 7,.cone 7 6,.cone 9 5,.cone 7 6,.cone 14 5,.cone 7 6,
     .cone 7 6,.cone 12 7,.cone 9 5,.cone 14 5,.cone 8 6,.cone 7 6,
     .cone 8 5]

theorem meter0EndPass : Reach (half 2) (output 2) :=
  reach (l:=meter0EndPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
