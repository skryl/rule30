import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def meter1EarlyPlan : List Part :=
  [.cone 10 6,.cone 8 6,.cone 8 6,.cone 9 5,.cone 7 6,.cone 9 6,
     .cone 12 5,.cone 7 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 7 6,
     .cone 8 5,.cone 10 8,.cone 7 5,.cone 10 5,.cone 7 6,.cone 10 5,
     .cone 10 5,.cone 11 8,.cone 7 6,.cone 10 6,.cone 7 6,.cone 7 6,
     .cone 6 6,.cone 8 5,.cone 8 5,.cone 7 6,.cone 8 5,.cone 7 6,
     .cone 8 5,.cone 7 6,.cone 7 6,.cone 9 6,.cone 9 5,.cone 8 9,
     .cone 6 5,.cone 7 5,.cone 7 5,.cone 7 5,.cone 7 6,
     .mask 16 6 2903 0x2111111010201111,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,
     .cone 7 4,.cone 6 5,.cone 14 9,.cone 6 4,
     .mask 38 8 2744 0x20204010101100020020020111010110200020,
     .cone 6 5,.cone 7 5,.cone 9 4,
     .mask 26 9 2683 0x35010200202020200000020000,
     .cone 6 6,.cone 7 5,.cone 7 6,
     .mask 19 6 2635 0x3020020020101020000,
     .cone 8 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 9 6,.cone 10 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 11 6,.cone 12 6,.cone 9 6,
     .cone 12 5,.cone 7 6,.cone 8 6,.cone 8 9,.cone 4 3,.cone 9 11,
     .cone 7 6,.cone 7 6,.cone 10 5,.cone 7 6,.cone 12 5,.cone 8 6,
     .cone 10 6,.cone 7 6,.cone 10 6,.cone 12 6,.cone 9 11,.cone 7 6,
     .mask 22 7 2259 0x3000102002301100020000,
     .cone 6 6,.cone 9 5,.cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,
     .cone 10 8,.cone 10 7,.cone 14 10,.cone 4 4,.cone 8 9,.cone 7 6,
     .cone 9 11,.cone 10 5,.cone 13 7,.cone 8 9,.cone 6 4,
     .mask 77 10 1975 0x23020001010202020001002000025002002000200200000200200200202002020001020000200,
     .cone 15 11,.cone 8 6,
     .mask 43 9 1889 0x3020011002000111130200011011100100200001020,
     .cone 5 4,.cone 6 4,
     .mask 35 10 1831 0x40200020002000211111102000020202000,
     .cone 7 5,.cone 10 5,.cone 7 6,.cone 7 4]

theorem meter1EarlyPass : Reach (merge 3) (half 3) :=
  reach (l:=meter1EarlyPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
