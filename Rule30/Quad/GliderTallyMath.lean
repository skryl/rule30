import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def h40Plan : List Part :=
    [.cone 3 3,.cone 7 6,.cone 11 6,.cone 9 6,.cone 10 6,.cone 10 6,
     .cone 7 6,.cone 6 5,.cone 6 6,.cone 7 6,.cone 9 5,.cone 7 6,
     .cone 14 5,.cone 7 6,.cone 7 6,.cone 12 7,.cone 10 6,.cone 11 6,
     .cone 12 6,.cone 8 6,.cone 8 6,.cone 7 6,.cone 8 6,.cone 10 6,
     .cone 15 5,.cone 14 5,.cone 7 6,.cone 7 6,.cone 8 6,.cone 8 6,
     .cone 12 6,.cone 9 6,.cone 7 6,.cone 10 6,.cone 11 6,.cone 8 6,
     .cone 8 6,.cone 10 6,.cone 8 6,.cone 8 6,.cone 12 6,.cone 3 2,
     .cone 10 7,.cone 6 6,.cone 10 5,.cone 7 5,.cone 12 9,.cone 6 6,
     .cone 7 5,.cone 11 7,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,
     .cone 15 11,.cone 9 5,.cone 7 6,.cone 9 5,.cone 11 8,.cone 8 5,
     .cone 8 6,.cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 12 6,.cone 12 5,.cone 8 6,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 13 5,.cone 7 6,.cone 10 6,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 11 6,.cone 9 6,.cone 10 6,
     .cone 15 5,.cone 10 6,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,
     .cone 15 11,.cone 6 5,.cone 7 4,.cone 6 5,.cone 14 9,.cone 6 4,
     .mask 38 8 1253 0x20204010101100020020020111010110200020,
     .cone 6 5,.cone 7 5,.cone 9 4,
     .mask 26 9 1192 0x35010200202020200000020000,
     .cone 6 6,.cone 7 5,.cone 7 6,
     .mask 19 6 1144 0x3020020020101020000,
     .cone 8 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 9 6,.cone 10 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 11 6,.cone 12 6,.cone 9 6,
     .cone 12 5,.cone 7 6,.cone 8 6,.cone 8 9,.cone 4 3,.cone 9 11,
     .cone 7 6,.cone 7 6,.cone 10 5,.cone 7 6,.cone 12 5,.cone 8 6,
     .cone 10 6,.cone 7 6,.cone 10 6,.cone 12 6,.cone 9 11,.cone 7 6,
     .mask 22 7 768 0x3000102002301100020000,
     .cone 6 6,.cone 9 5,.cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,
     .cone 10 8,.cone 10 7,.cone 14 10,.cone 4 4,.cone 8 9,.cone 7 6,
     .cone 6 6,.cone 7 6,.cone 14 5,.cone 7 6,.cone 6 5,.cone 7 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,
     .cone 6 5,.cone 9 5,.cone 6 5,.cone 8 5,.cone 7 6,.cone 7 6,
     .cone 9 6,.cone 7 5,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,
     .cone 15 11,.cone 9 5,.cone 7 6,.cone 9 5,.cone 11 8,.cone 8 5,
     .cone 8 6,.cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 9 5,.cone 9 5,.cone 12 5,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 11 5,.cone 6 6,
     .cone 10 5,.cone 9 6]

theorem h40Pass : Reach (entry .gain false) (exitAt false 1932) :=
  reach (l:=h40Plan) (by decide +kernel) (by decide +kernel)

private def h41Plan : List Part :=
    [.cone 5 3,
     .mask 38 8 2502 0x20204010101100020020020111010110200020,
     .cone 6 5,.cone 7 5,.cone 9 4,
     .mask 26 9 2441 0x35010200202020200000020000,
     .cone 6 6,.cone 7 5,.cone 7 6,
     .mask 19 6 2393 0x3020020020101020000,
     .cone 8 6,.cone 9 6,.cone 9 6,.cone 10 5,.cone 7 6,.cone 9 6,
     .cone 8 6,.cone 9 6,.cone 11 5,.cone 9 6,.cone 10 6,.cone 10 5,
     .cone 7 6,.cone 8 6,.cone 9 6,.cone 14 11,.cone 7 7,.cone 17 9,
     .cone 6 5,.cone 10 5,.cone 9 5,
     .mask 27 9 2096 0x350020200002020002000020000,
     .cone 5 4,
     .mask 20 8 2067 0x30201113020020020000,
     .cone 8 6,.cone 9 5,.cone 12 5,
     .mask 49 9 1964 0x2401020000200020011111302020020201102000200200000,
     .cone 7 6,.cone 9 6,.cone 11 6,.cone 7 6,.cone 9 6,.cone 7 6,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 13 5,.cone 9 6,.cone 8 6,
     .cone 8 6,.cone 16 9,.cone 4 4,
     .mask 16 9 1769 0x2020113020000020,
     .cone 1 0,
     .mask 44 9 1709 0x30020020000200011130211110100102000111002000,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 9 6,.cone 11 6,.cone 12 6,
     .cone 10 7,.cone 7 6,.cone 8 5,.cone 7 6,.cone 6 5,.cone 7 6,
     .cone 9 6,.cone 7 6,.cone 8 6,.cone 8 5,.cone 8 6,.cone 8 6,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 9 5,.cone 8 9,.cone 6 5,
     .cone 7 5,.cone 7 5,.cone 7 5,.cone 7 6,
     .mask 16 6 1412 0x2111111010201111,
     .cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,
     .cone 7 4,.cone 6 5,.cone 14 9,.cone 6 4,
     .mask 38 8 1253 0x20204010101100020020020111010110200020,
     .cone 6 5,.cone 7 5,.cone 9 4,
     .mask 26 9 1192 0x35010200202020200000020000,
     .cone 6 6,.cone 7 5,.cone 7 6,
     .mask 19 6 1144 0x3020020020101020000,
     .cone 8 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 9 6,.cone 10 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 11 6,.cone 12 6,.cone 9 6,
     .cone 12 5,.cone 7 6,.cone 8 6,.cone 8 9,.cone 4 3,.cone 9 11,
     .cone 7 6,.cone 7 6,.cone 10 5,.cone 7 6,.cone 12 5,.cone 8 6,
     .cone 10 6,.cone 7 6,.cone 10 6,.cone 12 6,.cone 9 11,.cone 7 6,
     .mask 22 7 768 0x3000102002301100020000,
     .cone 6 6,.cone 9 5,.cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,
     .cone 10 8,.cone 10 7,.cone 14 10,.cone 4 4,.cone 8 9,.cone 7 6,
     .cone 6 6,.cone 7 6,.cone 14 5,.cone 7 6,.cone 6 5,.cone 7 6,
     .cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,
     .cone 6 5,.cone 9 5,.cone 6 5,.cone 8 5,.cone 7 6,.cone 7 6,
     .cone 9 6,.cone 7 5,.cone 7 6,.cone 8 6,.cone 9 6,.cone 9 6,
     .cone 10 6,.cone 7 6,.cone 9 6,.cone 8 6,.cone 8 6,.cone 8 7,
     .cone 15 11,.cone 9 5,.cone 7 6,.cone 9 5,.cone 11 8,.cone 8 5,
     .cone 8 6,.cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 9 5,.cone 9 5,.cone 12 5,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 11 5,.cone 6 6,
     .cone 10 5,.cone 9 6]

theorem h41Pass : Reach (entry .gain true) (exitAt false 1955) :=
  reach (l:=h41Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
