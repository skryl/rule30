import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def driver1EndPlan : List Part :=
  [.cone 10 6,.cone 8 7,.cone 8 7,
     .mask 30 6 2456 0x300200200200202000002002000200,
     .cone 7 5,.cone 11 6,.cone 10 6,.cone 8 6,.cone 11 6,.cone 8 8,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 14 5,.cone 7 6,.cone 7 5,.cone 8 5,.cone 6 6,.cone 7 5,
     .cone 9 5,.cone 9 5,.cone 8 6,.cone 8 7,.cone 8 6,
     .mask 19 6 2181 0x5020000101010020000,
     .cone 7 6,.cone 11 6,.cone 7 6,.cone 9 6,.cone 12 5,.cone 7 6,
     .cone 8 6,.cone 8 6,.cone 12 5,.cone 7 6,.cone 10 5,.cone 7 6,
     .cone 10 5,.cone 8 6,.cone 7 6,.cone 10 7,.cone 7 6,.cone 6 6,
     .cone 10 5,.cone 7 6,.cone 11 5,.cone 7 5,.cone 10 5,.cone 10 5,
     .cone 7 6,.cone 8 9,.cone 7 6,.cone 6 6,.cone 7 6,.cone 15 5,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 7 6,.cone 9 6,.cone 8 6,
     .mask 73 8 1689 0x5020021110111002000020000200011102011020001002011113002002001110100000200,
     .cone 7 5,.cone 5 5,
     .mask 29 9 1636 0x30000204020020020001102000000,
     .cone 9 6,.cone 9 7,.cone 8 7,.cone 13 11,.cone 7 5,.cone 9 6,
     .cone 10 5,.cone 9 6,.cone 8 6,.cone 9 7,.cone 8 8,.cone 8 5,
     .mask 45 7 1441 0x302002020010001011102000000020202002001110111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 8 6,.cone 10 6,.cone 8 9,
     .cone 10 10,.cone 9 6,.cone 12 6,.cone 10 8,.cone 9 6,.cone 7 6,
     .cone 11 6,.cone 7 6,
     .mask 29 10 1251 0x30202023501102000000010200000,
     .cone 9 6,.cone 8 6,.cone 12 5,.cone 9 6,.cone 8 6,.cone 7 6,
     .cone 7 7,.cone 7 6,.cone 9 5,.cone 7 6,.cone 14 5,.cone 7 6,
     .cone 7 6,.cone 12 7,.cone 9 5,.cone 14 5,.cone 8 6,.cone 7 6,
     .cone 9 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 7 5,.cone 13 5,
     .cone 11 9,.cone 10 7,.cone 13 10,.cone 8 4,.cone 13 11,.cone 8 5,
     .cone 12 5,.cone 7 6,.cone 9 5,.cone 8 6,.cone 8 6,.cone 13 5,
     .cone 9 6,
     .mask 16 6 772 0x3111111001110011,
     .cone 2 1,
     .mask 14 6 754 0x40200102002020,
     .cone 8 6,.cone 7 6,.cone 7 5,.cone 7 5,.cone 9 5,.cone 7 6,
     .cone 8 6,.cone 8 6,.cone 12 5,.cone 8 6,.cone 7 6,.cone 7 6,
     .cone 7 6,.cone 9 6,.cone 7 6,.cone 8 6,.cone 8 6,.cone 12 5,
     .cone 7 6,.cone 18 5,.cone 10 6,.cone 8 6,.cone 8 6,.cone 9 5,
     .cone 7 6,.cone 8 6,.cone 9 6,.cone 9 5,.cone 9 5,.cone 9 6,
     .cone 9 9,.cone 9 11,.cone 7 6,.cone 9 11,.cone 10 5,.cone 13 7,
     .cone 8 9,.cone 6 4,
     .mask 77 10 229 0x23020001010202020001002000025002002000200200000200200200202002020001020000200,
     .cone 15 11,.cone 8 6,
     .mask 43 9 143 0x3020011002000111130200011011100100200001020,
     .cone 5 4,.cone 6 4,
     .mask 35 10 85 0x40200020002000211111102000020202000,
     .cone 7 5,.cone 10 5,.cone 7 6,.cone 8 5]

theorem driver1EndPass : Reach (merge 1) (output 1) :=
  reach (l:=driver1EndPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
