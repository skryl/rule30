import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def first0Plan : List Part :=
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
     .cone 11 6,.cone 8 6,.cone 8 6,.cone 8 6,.cone 7 6,.cone 9 5,
     .cone 7 6,
     .mask 50 10 1716 0x40010102020011102002023020020000000000200110111010,
     .cone 2 1]

theorem first0Pass : Reach (spot (.probe false false) 112 2410) (spot (.probe false false) 650 1713) :=
  reach (l:=first0Plan) (by decide +kernel) (by decide +kernel)

private def middle0Plan : List Part :=
    [.cone 8 3,.cone 13 11,.cone 10 6,.cone 12 6,.cone 7 6,.cone 9 6,
     .cone 10 6,.cone 10 6,.cone 11 5,.cone 10 6,.cone 11 10,.cone 8 6,
     .cone 8 6,.cone 11 5,.cone 7 6,.cone 8 8,.cone 5 4,.cone 8 8,
     .cone 7 6,.cone 6 4,.cone 13 8,.cone 8 5,.cone 5 5]

theorem middle0Pass : Reach (spot (.probe false false) 650 1713) (spot (.probe false false) 855 1445) :=
  reach (l:=middle0Plan) (by decide +kernel) (by decide +kernel)

private def before0Plan : List Part :=
    [.cone 7 6,.cone 7 5,.cone 6 6,.cone 9 6,
     .mask 15 6 1392 0x300202011100200,
     .cone 6 6,
     .mask 39 11 1341 0x300204020010200202020020200202001020020,
     .cone 5 4,.cone 5 4,.cone 14 11,.cone 3 2,
     .mask 58 11 1231 0x2002020020200020100011102040200110020020200000200020010200,
     .cone 6 4]

theorem before0Pass : Reach (spot (.probe false false) 855 1445) (spot (.probe false false) 1035 1223) :=
  reach (l:=before0Plan) (by decide +kernel) (by decide +kernel)

private def write0Plan : List Part :=
    [.cone 7 6,.cone 7 5,.cone 6 6,.cone 9 6,.cone 8 5,
     .mask 14 6 1384 0x30202002002020,
     .cone 6 5,.cone 8 6,.cone 7 6,.cone 10 6,.cone 10 5,.cone 7 6,
     .cone 9 6,.cone 10 6,.cone 8 6,.cone 7 6,.cone 7 6,.cone 10 6,
     .cone 9 11,.cone 12 10,.cone 10 5,
     .mask 43 8 1162 0x3000001020110200100101111130020010200100200,
     .cone 2 2]

theorem write0Pass : Reach (spot (.probe false false) 855 1445) (spot (.probe false false) 1081 1160) :=
  reach (l:=write0Plan) (by decide +kernel) (by decide +kernel)

private def finish0Plan : List Part :=
    [.cone 8 5,.cone 6 6,.cone 11 5,.cone 8 6,
     .mask 17 6 1095 0x30200111010202000,
     .cone 6 5,.cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,
     .mask 22 6 1022 0x2302000020000200202000,
     .cone 11 6,.cone 8 5,.cone 9 5,.cone 9 6,.cone 16 12,.cone 7 4,
     .cone 10 4,
     .mask 75 8 823 0x202002000202000200200200230200001010111100200020020202000000020020202002000,
     .cone 6 4,.cone 8 6,.cone 7 5,.cone 9 5,.cone 10 7,.cone 8 6,
     .cone 9 6,.cone 12 5,.cone 7 6,.cone 8 6,.cone 8 9,.cone 4 3,
     .cone 9 11,.cone 7 6,.cone 7 6,.cone 10 5,.cone 7 6,.cone 12 5,
     .cone 8 6,.cone 10 6,.cone 7 6,.cone 10 6,.cone 12 6,.cone 9 11,
     .cone 7 6,
     .mask 22 7 526 0x3000102002301100020000,
     .cone 6 6,.cone 9 5,.cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,
     .cone 10 8,.cone 10 7,.cone 14 10,.cone 4 4,.cone 8 9,.cone 7 6,
     .cone 6 6,.cone 7 6,.cone 14 5,.cone 7 6,.cone 6 5,.cone 7 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,
     .cone 6 5,.cone 9 5,.cone 6 5,.cone 8 5,.cone 7 6,.cone 7 6,
     .cone 9 6,.cone 7 5,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,
     .cone 15 11,.cone 6 5,.cone 7 4,.cone 6 5,.cone 14 9,.cone 1 1]

theorem finish0Pass : Reach (spot (.probe false false) 1081 1160) (exitAt true 1955) :=
  reach (l:=finish0Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
