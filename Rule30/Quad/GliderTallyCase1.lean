import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def first1Plan : List Part :=
    [.mask 47 11 2348 0x35002002020000200000011002020200020100200010020,
     .cone 6 6,.cone 9 5,.cone 8 5,.cone 9 5,.cone 7 5,.cone 7 6,
     .cone 10 7,.cone 7 6,.cone 7 6,.cone 11 6,.cone 9 6,.cone 10 6,
     .cone 10 6,.cone 12 5,.cone 7 6,.cone 8 9,.cone 7 7,.cone 7 6,
     .cone 6 6,.cone 15 5,.cone 8 6,.cone 6 6,.cone 7 6,.cone 7 6,
     .cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,.cone 6 5,
     .cone 9 5,.cone 6 5,.cone 8 6,.cone 6 2,.cone 11 8,
     .mask 48 11 1915 0x302001100200011113020202020001020010100202011101,
     .cone 5 4,.cone 6 4,
     .mask 35 10 1857 0x40200020002000211111102000020202000,
     .cone 11 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 7 6,.cone 8 6,
     .cone 10 6,.cone 11 6,.cone 12 6,.cone 8 6,.cone 10 6,.cone 9 6]

theorem first1Pass : Reach (spot (.probe false true) 112 2410) (spot (.probe false true) 650 1709) :=
  reach (l:=first1Plan) (by decide +kernel) (by decide +kernel)

private def middle1Plan : List Part :=
    [.cone 4 2,.cone 11 7,.cone 3 2,
     .mask 21 8 1656 0x211002002000202002000,
     .cone 8 4,.cone 11 8,.cone 7 6,.cone 8 9,.cone 9 6,.cone 12 6,
     .cone 8 6,.cone 8 6,.cone 10 6,.cone 6 6,.cone 7 6,.cone 8 4,
     .cone 11 6,.cone 7 6,.cone 10 7,.cone 11 6,.cone 9 7,.cone 9 5,
     .cone 7 6]

theorem middle1Pass : Reach (spot (.probe false true) 650 1709) (spot (.probe false true) 855 1440) :=
  reach (l:=middle1Plan) (by decide +kernel) (by decide +kernel)

private def before1Plan : List Part :=
    [.cone 7 6,.cone 9 5,
     .mask 115 12 1275 0x5500110111010111010102000002040200020001101020201020000110200002002002000023111020000202002002002020020001111111101,
     .cone 10 5,.cone 7 6,.cone 10 5,.cone 7 6,.cone 8 5,.cone 7 6]

theorem before1Pass : Reach (spot (.probe false true) 855 1440) (spot (.probe false true) 1035 1210) :=
  reach (l:=before1Plan) (by decide +kernel) (by decide +kernel)

private def write1Plan : List Part :=
    [.cone 7 6,.cone 9 5,
     .mask 115 12 1275 0x5500110111010111010102000002040200020001101020201020000110200002002002000023111020000202002002002020020001111111101,
     .cone 9 6,.cone 8 6,.cone 11 5,.cone 8 6,.cone 8 6,.cone 7 6,
     .cone 10 5,.cone 9 6,.cone 7 6,.cone 10 6,.cone 8 6]

theorem write1Pass : Reach (spot (.probe false true) 855 1440) (spot (.probe false true) 1081 1149) :=
  reach (l:=write1Plan) (by decide +kernel) (by decide +kernel)

private def finish1Plan : List Part :=
    [.cone 8 5,.cone 15 5,.cone 7 6,.cone 14 5,.cone 8 6,.cone 7 6,
     .cone 10 6,.cone 7 6,.cone 7 5,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 7 6,.cone 8 6,.cone 13 8,.cone 7 4,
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

theorem finish1Pass : Reach (spot (.probe false true) 1081 1149) (exitAt false 1932) :=
  reach (l:=finish1Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
