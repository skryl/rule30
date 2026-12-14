import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def h01Plan : List Part :=
    [.cone 10 5,.cone 8 6,.cone 13 5,.cone 7 6,.cone 8 6,.cone 14 5,
     .cone 7 6,.cone 11 5,.cone 6 6,.cone 15 4,.cone 7 6,.cone 8 6,
     .cone 8 6,.cone 7 6,.cone 8 6,.cone 7 7,.cone 8 9,.cone 11 6,
     .cone 9 6,.cone 12 6,.cone 10 6,.cone 9 8,.cone 10 6,.cone 9 7,
     .cone 10 6,.cone 10 6,.cone 10 6,.cone 11 6,.cone 9 5,.cone 7 6,
     .cone 7 6,.cone 11 6,
     .mask 20 6 2131 0x20020200200011111111,
     .cone 8 6,.cone 9 5,.cone 14 5,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 7 5,.cone 13 5,.cone 11 9,
     .cone 10 7,.cone 13 10,.cone 8 4,.cone 13 11,.cone 10 6,.cone 12 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 10 6,.cone 11 5,.cone 10 6,
     .cone 11 10,.cone 8 6,.cone 8 6,.cone 11 5,.cone 7 6,.cone 8 8,
     .cone 5 4,.cone 8 8,.cone 7 6,.cone 6 4,.cone 13 8,.cone 7 4,
     .mask 13 6 1680 0x3010201111111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 9 6,.cone 10 6,.cone 11 6,
     .cone 7 7,.cone 10 5,
     .mask 28 8 1498 0x3020200202002000101101020020,
     .cone 11 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 10 6,.cone 8 6,
     .cone 8 6,.cone 12 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 9 5,
     .cone 7 6,
     .mask 56 8 1274 0x20011130202002020000200000110200002000000020020020200000,
     .cone 2 2,
     .mask 22 9 1245 0x3020202400200200000000,
     .cone 8 5,.cone 7 5,.cone 10 5,
     .mask 25 9 1185 0x3111111131111111102002000,
     .cone 8 6,.cone 8 6,.cone 10 6,.cone 9 6,.cone 8 6,.cone 9 6,
     .cone 11 6,.cone 12 5,.cone 7 6,.cone 10 6,.cone 10 6,.cone 8 6,
     .cone 8 6,.cone 9 6,.cone 7 6,.cone 7 6,.cone 7 6,.cone 9 5,
     .cone 7 6,.cone 13 5,.cone 9 6,.cone 9 6,.cone 8 6,.cone 10 5,
     .cone 7 6,.cone 12 9,.cone 10 6,.cone 7 6,.cone 9 6,.cone 10 6,
     .cone 11 6,.cone 11 6,.cone 10 6,.cone 12 6,.cone 9 6,.cone 9 6,
     .cone 12 6,.cone 9 7,.cone 8 9,.cone 4 3,.cone 9 11,.cone 7 6,
     .cone 7 6,.cone 10 5,.cone 7 6,.cone 12 5,.cone 8 6,.cone 10 6,
     .cone 7 6,.cone 10 6,.cone 12 6,.cone 9 11,.cone 7 6,
     .mask 22 7 526 0x3000102002301100020000,
     .cone 6 6,.cone 9 5,.cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,
     .cone 10 8,.cone 10 7,.cone 14 10,.cone 4 4,.cone 8 9,.cone 7 6,
     .cone 6 6,.cone 7 6,.cone 14 5,.cone 7 6,.cone 6 5,.cone 7 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,
     .cone 6 5,.cone 9 5,.cone 6 5,.cone 8 5,.cone 7 6,.cone 7 6,
     .cone 9 6,.cone 7 5,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,
     .cone 15 11,.cone 6 5,.cone 7 4,.cone 6 5,.cone 14 9,.cone 1 1]

theorem h01Pass : Reach (entry (.probe false false) true) (exitAt true 1932) :=
  reach (l:=h01Plan) (by decide +kernel) (by decide +kernel)

private def h11Plan : List Part :=
    [.cone 1 1,
     .mask 55 10 2483 0x3002011000202020202000110020200000201110101102000202000,
     .cone 9 7,.cone 9 7,
     .mask 20 7 2434 0x30201102020000002000,
     .cone 7 7,
     .mask 15 6 2409 0x402020020020000,
     .cone 5 4,.cone 11 6,.cone 7 6,.cone 6 4,.cone 7 6,.cone 9 11,
     .cone 7 6,.cone 9 6,.cone 9 6,.cone 9 7,.cone 7 6,.cone 9 6,
     .cone 12 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 9 6,.cone 7 6,
     .cone 9 6,.cone 9 6,.cone 10 5,.cone 8 9,.cone 14 6,.cone 8 7,
     .cone 13 5,.cone 7 6,.cone 10 6,.cone 8 6,.cone 7 6,.cone 10 6,
     .cone 12 6,.cone 10 6,.cone 8 6,.cone 8 6,.cone 9 6,.cone 18 5,
     .cone 8 6,.cone 8 6,.cone 8 6,.cone 10 6,.cone 8 8,.cone 8 7,
     .cone 9 7,.cone 10 6,.cone 10 6,.cone 10 6,.cone 9 6,.cone 8 6,
     .cone 7 6,.cone 8 5,.cone 7 6,.cone 14 5,.cone 7 6,.cone 8 6,
     .cone 10 6,.cone 8 6,.cone 8 6,.cone 11 5,.cone 7 6,.cone 9 6,
     .cone 13 5,.cone 7 6,.cone 10 5,.cone 15 5,.cone 7 6,.cone 15 5,
     .cone 9 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 13 5,
     .cone 8 6,.cone 10 7,.cone 7 6,.cone 10 5,.cone 11 5,.cone 7 6,
     .cone 9 5,.cone 10 5,.cone 7 6,.cone 8 5,.cone 13 5,.cone 8 6,
     .cone 9 5,.cone 14 5,.cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,
     .cone 9 5,.cone 7 6,.cone 7 5,.cone 13 5,.cone 11 9,.cone 10 7,
     .cone 13 10,.cone 8 4,.cone 13 11,.cone 10 6,.cone 12 6,.cone 7 6,
     .cone 9 6,.cone 10 6,.cone 10 6,.cone 11 5,.cone 10 6,.cone 11 10,
     .cone 8 6,.cone 8 6,.cone 11 5,.cone 7 6,.cone 8 8,.cone 5 4,
     .cone 8 8,.cone 7 6,.cone 6 4,.cone 13 8,.cone 7 4,
     .mask 13 6 941 0x3010201111111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 7 5,.cone 6 6,
     .mask 34 8 849 0x4020010200202020020200202001020020,
     .cone 2 2,
     .mask 63 10 768 0x302501101020211020002020020001020000001102001110200201102000200,
     .cone 7 5,.cone 6 5,.cone 6 5,.cone 3 3,.cone 11 8,.cone 4 4,
     .cone 7 6,.cone 10 5,.cone 7 6,.cone 8 5,.cone 7 6,.cone 8 5,
     .cone 7 6,.cone 10 5,
     .mask 42 6 583 0x202020200020000202020200100202000110200000,
     .cone 7 6,.cone 8 6,.cone 9 6,.cone 10 6,.cone 6 6,.cone 12 5,
     .cone 8 6,.cone 7 5,.cone 11 5,.cone 9 6,.cone 9 6,.cone 14 5,
     .cone 8 6,.cone 10 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 13 5,
     .cone 8 6,.cone 8 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 6 6,.cone 6 5,
     .mask 37 6 239 0x3020002110020002000001011110110200200,
     .cone 6 4,.cone 7 4,.cone 11 8,.cone 6 4,.cone 6 5,.cone 10 5,
     .mask 25 9 152 0x3111111131111111102002000,
     .cone 8 6,.cone 8 6,.cone 10 6,.cone 10 6,.cone 7 7,.cone 11 6,
     .cone 18 5,.cone 9 6]

theorem h11Pass : Reach (entry (.probe false true) true) (exitAt false 1909) :=
  reach (l:=h11Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
