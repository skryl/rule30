import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def first3Plan : List Part :=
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

theorem first3Pass : Reach (spot (.probe true true) 112 2410) (spot (.probe true true) 650 1709) :=
  reach (l:=first3Plan) (by decide +kernel) (by decide +kernel)

private def middle3Plan : List Part :=
    [.cone 12 6,.cone 15 5,.cone 7 6,.cone 7 6,.cone 11 6,.cone 12 6,
     .cone 6 6,.cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,
     .cone 3 2,.cone 10 7,.cone 6 5,.cone 9 5,.cone 6 5,.cone 8 5,
     .cone 7 6,.cone 7 6,.cone 9 6,.cone 7 5,.cone 7 6,.cone 9 6,
     .cone 8 8,.cone 12 6,.cone 8 6,.cone 6 5,.cone 6 6]

theorem middle3Pass : Reach (spot (.probe true true) 650 1709) (spot (.probe true true) 890 1394) :=
  reach (l:=middle3Plan) (by decide +kernel) (by decide +kernel)

private def before3Plan : List Part :=
    [.cone 11 5,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,.cone 7 4,
     .cone 6 5,.cone 14 9,.cone 6 4,
     .mask 34 8 1244 0x4010101100020020020111010110200020,
     .cone 12 6,.cone 9 7,.cone 9 5]

theorem before3Pass : Reach (spot (.probe true true) 890 1394) (spot (.probe true true) 1035 1202) :=
  reach (l:=before3Plan) (by decide +kernel) (by decide +kernel)

private def write3Plan : List Part :=
    [.cone 11 5,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,.cone 7 4,
     .cone 6 5,.cone 14 9,.cone 6 4,
     .mask 38 8 1240 0x20204010101100020020020111010110200020,
     .cone 6 5,.cone 7 5,.cone 9 4,
     .mask 26 9 1179 0x35010200202020200000020000,
     .cone 6 6,.cone 8 6,.cone 10 5]

theorem write3Pass : Reach (spot (.probe true true) 890 1394) (spot (.probe true true) 1081 1148) :=
  reach (l:=write3Plan) (by decide +kernel) (by decide +kernel)

private def finish3Plan : List Part :=
    [.cone 7 6,.cone 8 6,
     .mask 47 9 1067 0x50200020020020113020000200100110200020020000000,
     .cone 7 5,.cone 7 6,.cone 8 5,.cone 10 5,.cone 12 5,.cone 7 6,
     .cone 9 5,
     .mask 75 11 888 0x211101110201102020002000002020110000200202301020200010202002500002002000000,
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
     .cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 9 5,.cone 12 5,.cone 8 6,
     .cone 7 6,.cone 9 6,.cone 7 6,.cone 11 5,.cone 6 6,.cone 10 5,
     .cone 9 6]

theorem finish3Pass : Reach (spot (.probe true true) 1081 1148) (exitAt false 1932) :=
  reach (l:=finish3Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
