import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def meter0EarlyPlan : List Part :=
  [.cone 10 6,.cone 8 7,.cone 9 5,.cone 8 6,.cone 10 9,.cone 8 5,
     .cone 6 5,.cone 10 5,
     .mask 15 6 3625 0x402002020101011,
     .cone 9 6,.cone 8 7,.cone 12 6,.cone 8 6,.cone 12 6,.cone 14 7,
     .cone 7 6,.cone 6 4,.cone 9 5,.cone 9 5,.cone 8 5,
     .mask 28 7 3447 0x4300200200202000000020020000,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 6 6,.cone 9 5,.cone 14 10,
     .cone 8 6,.cone 9 6,.cone 9 6,.cone 9 6,.cone 8 6,.cone 7 5,
     .cone 7 6,.cone 8 6,
     .mask 37 8 3254 0x3020201100002002001111021111001102020,
     .cone 6 5,.cone 7 6,.cone 10 5,.cone 7 5,.cone 9 5,.cone 7 6,
     .mask 36 6 3147 0x301020010110002011020020200111102000,
     .cone 7 6,.cone 8 6,.cone 10 6,.cone 7 6,.cone 7 6,.cone 9 6,
     .cone 8 6,.cone 15 5,.cone 9 6,.cone 9 6,.cone 7 6,.cone 8 9,
     .cone 7 6,.cone 12 6,
     .mask 30 6 2950 0x301020011102002020020020202000,
     .cone 5 4,
     .mask 23 7 2918 0x31111111301020200002000,
     .cone 10 5,.cone 7 6,.cone 8 6,.cone 9 6,.cone 7 6,.cone 11 6,
     .mask 41 8 2795 0x20150100010200111111000200000110020110200,
     .cone 9 5,.cone 7 6,.cone 10 6,.cone 8 9,.cone 5 5,.cone 11 9,
     .cone 7 6,.cone 10 6,.cone 8 6,.cone 10 6,.cone 8 6,.cone 8 6,
     .cone 10 6,.cone 11 6,.cone 8 6,.cone 10 5,.cone 8 6,.cone 15 5,
     .cone 8 6,.cone 8 6,.cone 6 5,.cone 7 6,.cone 8 5,.cone 11 5,
     .cone 13 5,.cone 11 8,.cone 9 6,.cone 7 6,.cone 10 6,.cone 11 6,
     .cone 7 6,.cone 9 6,.cone 9 6,.cone 7 7,.cone 8 8,.cone 7 6,
     .cone 7 6,.cone 8 6,.cone 9 6,.cone 9 8,.cone 10 6,.cone 8 7,
     .cone 10 7,.cone 9 6,.cone 15 5,.cone 7 6,.cone 9 6,.cone 9 6,
     .cone 7 6,.cone 10 6,.cone 9 6,.cone 12 6,.cone 11 6]

theorem meter0EarlyPass : Reach (merge 2) (half 2) :=
  reach (l:=meter0EarlyPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
