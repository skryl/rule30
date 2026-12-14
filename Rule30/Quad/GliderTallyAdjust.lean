import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def suppressPlan : List Part :=
    [.cone 10 5,.cone 8 6,.cone 7 6,.cone 10 5,.cone 15 5,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 15 5,.cone 12 5,
     .cone 7 6,.cone 16 5,.cone 11 9,.cone 7 5,.cone 7 6,.cone 8 6,
     .cone 6 5,.cone 9 7,.cone 5 4,.cone 12 9,.cone 7 4,.cone 8 5,
     .cone 9 5,.cone 8 6,.cone 16 12,.cone 7 6,.cone 8 6,.cone 12 5,
     .cone 7 6,.cone 8 9,.cone 9 7,.cone 9 7,.cone 9 9,.cone 4 4,
     .cone 5 4,.cone 10 9,.cone 6 6,.cone 15 5,.cone 7 6,.cone 6 6,
     .cone 7 6,.cone 8 6,.cone 9 6,.cone 10 6,.cone 8 6,.cone 13 5,
     .cone 8 6,.cone 8 6,.cone 10 6,.cone 10 6,.cone 10 6,.cone 7 6,
     .cone 7 6,.cone 8 6,.cone 8 6,.cone 10 6,.cone 8 6,.cone 7 6,
     .cone 10 5,.cone 8 6,.cone 9 5,.cone 7 6,.cone 8 6,.cone 8 8,
     .cone 8 6,.cone 15 4,.cone 10 6,.cone 7 6,.cone 11 8,.cone 9 10,
     .cone 8 6,.cone 10 6,.cone 8 6,.cone 7 6,.cone 8 6,.cone 10 6,
     .cone 8 6,.cone 15 10,.cone 7 5,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 10 6,.cone 7 6,.cone 7 6,.cone 14 5,.cone 8 6,.cone 8 6,
     .cone 9 6,.cone 10 6,.cone 8 6,.cone 11 6,.cone 9 6,.cone 7 6,
     .cone 7 6,.cone 7 6,.cone 10 5,.cone 7 6,.cone 8 5,.cone 7 6,
     .cone 11 6,.cone 9 10,.cone 4 2,.cone 10 7,.cone 9 5,.cone 8 6,
     .cone 7 6,.cone 9 6,.cone 9 5,.cone 11 5,.cone 9 5,.cone 7 6,
     .cone 8 7,.cone 10 6,.cone 11 5,.cone 7 6,.cone 9 6,.cone 14 5,
     .cone 8 6,.cone 9 6,.cone 7 6,.cone 4 4,.cone 12 9,.cone 7 5,
     .cone 8 6,.cone 7 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 11 6,
     .cone 12 6,.cone 12 8,.cone 7 5,.cone 7 6,.cone 12 5,.cone 8 6,
     .cone 13 10,.cone 9 6,.cone 10 6,.cone 10 5,.cone 7 6,.cone 11 5,
     .cone 7 6,.cone 8 6,.cone 14 5,.cone 7 6,.cone 7 6,.cone 8 7,
     .cone 5 5,
     .mask 33 7 767 0x302020200011110101010200020002000,
     .cone 7 6,.cone 6 5,.cone 8 5,.cone 7 5,.cone 9 10,.cone 12 5,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 10 8,.cone 8 6,.cone 7 6,
     .cone 7 6,.cone 8 5,.cone 8 5,.cone 8 8,.cone 9 11,.cone 7 6,
     .cone 9 5,.cone 8 6,.cone 10 6,.cone 10 6,.cone 15 5,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 7 6,.cone 8 5,.cone 7 6,.cone 8 6,
     .cone 8 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 8 5,.cone 12 5,
     .cone 11 8,.cone 5 5,.cone 7 4,.cone 8 5,.cone 8 6,.cone 8 6,
     .cone 7 6,.cone 9 6,.cone 12 5,.cone 7 6,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 12 6,.cone 8 6,.cone 15 5,.cone 8 6,.cone 8 6,
     .cone 8 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 10 6,.cone 8 6,
     .cone 9 6,.cone 12 5,.cone 13 5]

theorem suppressPass : Reach (alter .gain true 2467) (exitAt false 1909) :=
  reach (l:=suppressPlan) (by decide +kernel) (by decide +kernel)

private def keepPlan : List Part :=
    [.cone 3 3,.cone 7 6,.cone 11 6,.cone 9 6,.cone 10 6,.cone 10 6,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 7 6,.cone 9 6,.cone 11 5,
     .cone 7 6,.cone 7 6,.cone 11 5,.cone 7 6,.cone 15 5,.cone 8 6,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 8 5,.cone 7 6,.cone 7 6,
     .cone 7 5,.cone 14 5,.cone 7 6,.cone 7 6,.cone 10 5,.cone 7 6,
     .cone 14 5,.cone 7 6,.cone 8 6,.cone 8 8,.cone 8 6,.cone 7 6,
     .cone 11 5,.cone 7 6,.cone 8 5,.cone 12 5,.cone 7 6,.cone 7 6,
     .cone 10 5,.cone 7 6,.cone 9 6,.cone 11 7,.cone 7 5,.cone 8 6,
     .cone 7 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 7 6,.cone 9 6,
     .cone 7 5,.cone 7 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 9 8,
     .cone 7 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 9 6,
     .mask 35 9 1823 0x20240200200202000010200020002000110,
     .cone 8 4,.cone 9 6,.cone 8 8,.cone 7 5,
     .mask 26 7 1753 0x25011020002000202002020020,
     .cone 7 6,.cone 7 4,.cone 7 6,
     .mask 103 10 1597 0x3020020200200200230111020002020020011001110202000111020202002002000020002020011130200202301001020000000,
     .cone 6 5,.cone 7 5,.cone 8 5,.cone 8 7,.cone 8 6,.cone 8 7,
     .cone 9 6,.cone 9 6,.cone 8 9,.cone 8 7,.cone 10 7,.cone 8 5,
     .cone 7 6,.cone 8 5,.cone 7 6,.cone 16 5,.cone 7 6,.cone 15 11,
     .cone 6 5,.cone 8 5,
     .mask 42 11 1328 0x301601100101110202000020002001130200000200,
     .cone 7 6,.cone 7 6,.cone 11 5,.cone 8 6,.cone 7 6,.cone 7 5,
     .cone 11 5,.cone 7 6,.cone 7 6,.cone 8 6,.cone 15 5,.cone 7 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 7 6,.cone 8 5,.cone 7 6,
     .cone 8 6,.cone 9 6,.cone 8 6,.cone 9 6,.cone 12 6,.cone 11 9,
     .cone 8 6,
     .mask 62 11 960 0x30100102002001020020000002000110113010202000000020010200000000,
     .cone 2 2,.cone 10 9,.cone 10 7,.cone 14 10,.cone 4 4,.cone 8 9,
     .cone 7 6,.cone 6 6,.cone 7 6,.cone 14 5,.cone 7 6,.cone 6 5,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,
     .cone 10 7,.cone 7 6,.cone 10 6,.cone 11 6,.cone 12 6,.cone 7 6,
     .cone 8 6,.cone 9 6,.cone 7 6,.cone 7 6,.cone 9 6,.cone 15 5,
     .cone 9 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 11 6,.cone 8 6,
     .cone 13 5,
     .mask 55 6 474 0x3111111010202000110000102040200020000010202001010200001,
     .cone 7 6,.cone 8 6,.cone 8 6,.cone 10 6,.cone 11 6,.cone 8 8,
     .cone 7 6,.cone 9 11,.cone 10 5,.cone 13 7,.cone 8 9,.cone 9 6,
     .cone 18 11,.cone 3 2,.cone 12 6,.cone 3 2,.cone 10 7,.cone 6 6,
     .cone 10 5,.cone 7 5,.cone 12 9,.cone 6 6,.cone 7 5,.cone 11 7,
     .cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 7 6,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,
     .cone 7 4,.cone 6 5,.cone 14 9,.cone 1 1]

theorem keepPass : Reach (alter .spend false 2435) (exitAt true 1955) :=
  reach (l:=keepPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
