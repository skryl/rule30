import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def first2Plan : List Part :=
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

theorem first2Pass : Reach (spot (.probe true false) 112 2410) (spot (.probe true false) 650 1709) :=
  reach (l:=first2Plan) (by decide +kernel) (by decide +kernel)

private def middle2Plan : List Part :=
    [.cone 12 6,.cone 15 5,.cone 7 6,.cone 7 6,.cone 11 6,.cone 12 6,
     .cone 6 6,.cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 12 6,
     .cone 3 2,.cone 10 7,.cone 6 5,.cone 9 5,.cone 6 5,.cone 8 5,
     .cone 7 6,.cone 7 6,.cone 9 6,.cone 7 5,.cone 7 6,.cone 9 6,
     .cone 8 8,.cone 12 6,.cone 8 6,.cone 6 5,.cone 6 6]

theorem middle2Pass : Reach (spot (.probe true false) 650 1709) (spot (.probe true false) 890 1394) :=
  reach (l:=middle2Plan) (by decide +kernel) (by decide +kernel)

private def ridgePlan : List Part :=
    [.cone 11 5,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,.cone 7 4,
     .cone 6 5,.cone 14 9,.cone 8 6]

theorem ridgePass : Reach (spot (.probe true false) 890 1394) (spot (.probe true false) 973 1286) :=
  reach (l:=ridgePlan) (by decide +kernel) (by decide +kernel)

private def before2Plan : List Part :=
    [.cone 9 5,.cone 6 5,.cone 13 5,.cone 7 6,.cone 7 6,.cone 8 6,
     .cone 6 5,.cone 6 6]

theorem before2Pass : Reach (spot (.probe true false) 973 1286) (spot (.probe true false) 1035 1206) :=
  reach (l:=before2Plan) (by decide +kernel) (by decide +kernel)

private def write2Plan : List Part :=
    [.cone 11 5,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,.cone 7 4,
     .cone 6 5,.cone 14 9,.cone 8 6,
     .mask 71 11 1199 0x20202113020002002020102040200102020111111001100200000200201110101102000,
     .cone 10 5,.cone 9 6,.cone 9 6,.cone 9 5]

theorem write2Pass : Reach (spot (.probe true false) 890 1394) (spot (.probe true false) 1081 1147) :=
  reach (l:=write2Plan) (by decide +kernel) (by decide +kernel)

private def finish2Plan : List Part :=
    [.cone 11 7,.cone 8 5,.cone 8 7,.cone 9 4,.cone 7 6,.cone 12 5,
     .cone 7 6,.cone 10 6,.cone 9 6,.cone 7 6,.cone 9 6,.cone 9 6,
     .cone 8 6,.cone 6 5,.cone 6 6,.cone 11 5,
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

theorem finish2Pass : Reach (spot (.probe true false) 1081 1147) (exitAt false 1932) :=
  reach (l:=finish2Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
