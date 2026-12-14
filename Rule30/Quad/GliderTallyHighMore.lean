import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def h21Plan : List Part :=
    [.cone 11 5,.cone 9 6,.cone 8 6,.cone 13 5,.cone 7 6,.cone 9 6,
     .cone 15 5,.cone 7 6,.cone 8 6,.cone 14 5,.cone 7 6,.cone 8 6,
     .cone 8 6,.cone 10 6,.cone 7 6,.cone 7 6,.cone 7 6,.cone 15 5,
     .cone 7 6,.cone 7 6,.cone 10 6,.cone 6 6,.cone 7 6,.cone 8 4,
     .cone 11 6,.cone 7 6,.cone 10 7,.cone 11 6,.cone 9 7,.cone 9 5,
     .cone 7 6,.cone 7 6,.cone 11 6,
     .mask 20 6 2131 0x20020200200011111111,
     .cone 8 6,.cone 9 5,.cone 14 5,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 7 5,.cone 13 5,.cone 11 9,
     .cone 10 7,.cone 13 10,.cone 8 4,.cone 13 11,.cone 10 6,.cone 12 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 10 6,.cone 11 5,.cone 10 6,
     .cone 11 10,.cone 8 6,.cone 8 6,.cone 10 6,.cone 7 6,.cone 10 6,
     .cone 10 6,.cone 8 6,.cone 10 6,.cone 9 6,.cone 18 5,.cone 8 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 14 5,.cone 7 6,.cone 12 5,.cone 7 6,.cone 7 6,.cone 11 5,
     .cone 7 6,.cone 9 6,.cone 6 6,.cone 6 6,.cone 14 5,.cone 11 5,
     .cone 7 6,.cone 7 6,.cone 8 6,.cone 10 6,.cone 7 6,.cone 9 6,
     .cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 9 5,.cone 7 6,
     .cone 9 5,.cone 11 8,.cone 8 5,.cone 8 6,.cone 7 6,.cone 13 5,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 7 6,
     .cone 12 6,.cone 12 5,.cone 8 6,.cone 8 6,.cone 7 6,.cone 9 6,
     .cone 13 5,.cone 7 6,.cone 10 6,.cone 7 6,.cone 7 6,.cone 8 7,
     .cone 13 9,.cone 8 6,.cone 8 6,.cone 9 6,.cone 7 6,.cone 7 7,
     .cone 11 5,
     .mask 57 7 893 0x601100110101102002020001102020000200202000200001101111111,
     .cone 7 3,.cone 6 5,
     .mask 21 6 847 0x302020001020020000200,
     .cone 7 6,.cone 9 7,.cone 5 5,.cone 7 6,.cone 7 5,.cone 7 6,
     .cone 12 5,.cone 7 6,
     .mask 24 7 739 0x230200000110200020100200,
     .cone 6 5,.cone 6 5,.cone 9 5,.cone 7 6,.cone 9 6,.cone 7 5,
     .cone 8 6,.cone 10 5,.cone 8 6,.cone 10 5,.cone 9 6,.cone 9 11,
     .cone 9 11,.cone 6 6,.cone 13 5,.cone 7 6,.cone 8 6,.cone 8 6,
     .cone 7 6,.cone 13 5,.cone 11 5,.cone 9 6,
     .mask 15 6 476 0x302001020202000,
     .cone 7 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 6,
     .cone 8 5,.cone 10 7,.cone 5 4,.cone 9 7,.cone 8 7,.cone 9 6,
     .cone 10 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .mask 27 7 273 0x302011101020020200000200200,
     .cone 11 6,
     .mask 25 6 224 0x3010200200200111110200000,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 11 6,
     .cone 8 8,.cone 10 5,.cone 7 6,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 13 5,.cone 6 6,.cone 10 5,.cone 11 5]

theorem h21Pass : Reach (entry (.probe true false) true) (exitAt false 1909) :=
  reach (l:=h21Plan) (by decide +kernel) (by decide +kernel)

private def h31Plan : List Part :=
    [.cone 1 1,
     .mask 55 10 2483 0x3002011000202020202000110020200000201110101102000202000,
     .cone 9 7,.cone 9 7,
     .mask 20 7 2434 0x30201102020000002000,
     .cone 7 7,
     .mask 15 6 2409 0x402020020020000,
     .cone 5 4,.cone 11 6,.cone 7 6,.cone 6 4,.cone 7 6,.cone 9 11,
     .cone 7 6,.cone 9 6,.cone 9 6,.cone 9 7,.cone 7 6,.cone 8 5,
     .cone 7 6,.cone 9 5,.cone 9 5,.cone 9 11,.cone 5 5,.cone 7 6,
     .cone 12 10,.cone 6 4,.cone 9 4,
     .mask 98 10 2073 0x30020200020002020400200002020000010200201020020201102000000020110111102000102011102020202000000200,
     .cone 6 5,.cone 7 5,
     .mask 165 11 1832 0x302000110002050102000102011301011020002001110200000000202002023020020001111101100102002011002002000000010020200002020020000202110200020002000200001102020000200020000,
     .cone 1 1,
     .mask 32 7 1791 0x30110202000002002000021101111111,
     .cone 8 6,.cone 10 5,.cone 8 6,.cone 7 6,.cone 14 5,.cone 8 6,
     .cone 14 5,.cone 7 6,.cone 9 6,
     .mask 23 8 1642 0x20240101002000200002000,
     .cone 7 4,.cone 7 4,
     .mask 15 6 1604 0x300202011100200,
     .cone 4 4,
     .mask 21 7 1575 0x202020011302002011000,
     .mask 69 6 1487 0x302011111020020020111101020200011113020020010020011002020001020000200,
     .cone 6 6,.cone 8 6,.cone 12 6,.cone 9 6,.cone 9 7,.cone 9 6,
     .cone 12 6,.cone 11 8,.cone 5 2,
     .mask 91 10 1266 0x2304020010020100020020020020113020001111010020020011020020200011011130200002024010200000020,
     .cone 2 2,
     .mask 26 6 1230 0x20202000020200011101020020,
     .cone 1 0,
     .mask 96 10 1115 0x211102020204020002002020002002001100102020111130200200201110100102020200202021113020010020020020,
     .cone 11 5,.cone 7 6,.cone 8 5,.cone 7 6,.cone 9 5,.cone 8 6,
     .mask 18 6 1027 0x302000202011020020,
     .cone 6 6,.cone 8 5,.cone 12 5,.cone 7 6,.cone 10 5,.cone 7 5,
     .cone 9 5,.cone 9 7,.cone 7 6,.cone 7 5,.cone 8 5,.cone 7 6,
     .cone 10 6,.cone 8 9,.cone 8 7,.cone 10 6,.cone 9 6,.cone 8 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 8 6,
     .cone 7 6,.cone 8 6,.cone 11 6,.cone 9 6,.cone 14 5,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 9 6,.cone 9 6,
     .cone 7 6,.cone 14 5,.cone 7 6,.cone 9 6,.cone 11 9,.cone 10 6,
     .cone 11 6,.cone 7 7,.cone 9 6,.cone 10 6,
     .mask 18 6 479 0x302020110102002000,
     .cone 7 6,.cone 8 6,.cone 6 6,.cone 7 6,.cone 15 5,.cone 7 6,
     .cone 8 6,.cone 9 6,.cone 7 6,.cone 8 6,.cone 7 6,.cone 7 7,
     .cone 10 6,.cone 14 6,.cone 10 7,.cone 9 5,.cone 8 6,.cone 7 6,
     .cone 9 6,.cone 9 5,.cone 9 4,.cone 11 7,.cone 8 6,.cone 8 8,
     .cone 6 6,.cone 10 5,.cone 15 10,.cone 12 5,.cone 7 6,.cone 8 5,
     .cone 8 5,.cone 14 5,.cone 15 5]

theorem h31Pass : Reach (entry (.probe true true) true) (exitAt false 1909) :=
  reach (l:=h31Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
