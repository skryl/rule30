import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def relayPlan : List Part :=
    [.cone 8 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 9 5,.cone 7 5,
     .cone 12 5,
     .mask 43 11 1073 0x4001002000113023011002000000014020000002000,
     .cone 1 1,
     .mask 38 10 1027 0x30201113010202020020202000200002010200,
     .cone 7 6,.cone 9 6,.cone 14 8,.cone 6 5,.cone 6 5,
     .mask 21 6 947 0x300200202011001110200,
     .cone 8 6,.cone 9 5,
     .mask 38 7 874 0x20020020211110011102001110200011020000,
     .cone 5 4,.cone 6 5,.cone 11 5,.cone 13 9,.cone 4 3,.cone 9 11,
     .cone 7 6,.cone 8 6,.cone 9 6,.cone 8 6,.cone 7 6,.cone 8 7,
     .cone 9 5,
     .mask 35 11 701 0x35010202002000011000200202010020000,
     .cone 6 5,.cone 10 6,.cone 11 5,.cone 7 6,.cone 9 6,.cone 13 10,
     .cone 8 6,.cone 6 6,.cone 10 5,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 9 5,.cone 7 6,.cone 10 5,.cone 7 6,.cone 13 5,.cone 6 6,
     .cone 10 8,.cone 5 4,.cone 6 4,
     .mask 55 9 395 0x3021110202002000111000202002001010020111102000020101020,
     .cone 10 7,.cone 13 6,.cone 10 7,.cone 7 6,.cone 8 5,.cone 7 6,
     .cone 6 5,.cone 7 6,.cone 9 6,.cone 7 6,.cone 8 6,.cone 8 5,
     .cone 8 6,.cone 8 6,.cone 8 6,.cone 7 6,.cone 9 6,.cone 9 5,
     .cone 8 9,.cone 6 5,.cone 7 5,.cone 7 5,.cone 7 5,.cone 7 6,
     .mask 16 6 137 0x2111111010201111,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,
     .cone 7 4,.cone 6 5,.cone 14 9,.cone 1 1]

theorem relayPass : Reach (resetAt (.probe false true) 1210 false true) (exitAt true 1955) :=
  reach (l:=relayPlan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
