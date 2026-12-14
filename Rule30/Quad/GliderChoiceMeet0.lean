import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def driver00Plan : List Part :=
  [.cone 3 3,.cone 7 6,.cone 11 6,.cone 9 6,.cone 10 6,.cone 10 6,
     .cone 7 6,.cone 6 5,.cone 6 6,.cone 7 6,.cone 9 5,.cone 7 6,
     .cone 14 5,.cone 7 6,.cone 7 6,.cone 12 7,.cone 9 5,.cone 14 5,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 9 5,.cone 7 6,
     .cone 7 5,.cone 13 5,.cone 11 9,.cone 10 7,.cone 13 10,.cone 8 4,
     .cone 13 11,.cone 10 6,.cone 12 6,.cone 7 6,.cone 9 6,.cone 10 6,
     .cone 10 6,.cone 11 5,.cone 10 6,.cone 11 10,.cone 8 6,.cone 8 6,
     .cone 11 5,.cone 7 6,.cone 8 8,.cone 5 4,.cone 8 8,.cone 7 6,
     .cone 6 4,.cone 13 8,.cone 7 4,
     .mask 13 6 2177 0x3010201111111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 11 5,.cone 8 6,.cone 9 6,
     .cone 7 6,.cone 10 5,.cone 7 6,.cone 8 6,.cone 6 6,.cone 9 5,
     .cone 9 11,.cone 12 10,.cone 10 5,.cone 17 11,.cone 9 6,.cone 9 7,
     .cone 12 8,.cone 7 4,.cone 6 5,.cone 11 6,.cone 11 6,.cone 7 6,
     .cone 8 6,.cone 12 6,.cone 9 6,.cone 7 6,.cone 12 5,.cone 10 6,
     .cone 7 6,.cone 7 6,.cone 11 6,.cone 11 6,.cone 11 6,.cone 5 4]

theorem driver00Pass : Reach (driver false false) (merge 0) :=
  reach (l:=driver00Plan) (by decide +kernel) (by decide +kernel)

private def driver01Plan : List Part :=
  [.cone 6 5,.cone 7 6,.cone 9 6,.cone 9 6,.cone 13 5,.cone 11 9,
     .cone 10 7,.cone 13 10,.cone 8 4,.cone 13 11,.cone 10 6,.cone 12 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 10 6,.cone 11 5,.cone 10 6,
     .cone 11 10,.cone 8 6,.cone 8 6,.cone 11 5,.cone 7 6,.cone 8 8,
     .cone 5 4,.cone 8 8,.cone 7 6,.cone 6 4,.cone 13 8,.cone 7 4,
     .mask 13 6 2419 0x3010201111111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 11 5,.cone 8 6,.cone 9 6,
     .cone 7 6,.cone 11 5,.cone 7 6,.cone 10 6,.cone 8 6,.cone 7 6,
     .cone 15 5,.cone 8 6,.cone 7 6,.cone 12 5,.cone 8 6,.cone 10 6,
     .cone 9 6,.cone 9 6,.cone 10 5,.cone 8 6,.cone 7 6,.cone 14 5,
     .cone 7 6,.cone 7 6,.cone 8 5,.cone 9 5,.cone 8 6,.cone 6 5,
     .cone 8 5,.cone 7 6,.cone 8 5,.cone 8 5,.cone 8 6,.cone 8 4,
     .cone 7 6,.cone 7 6,.cone 10 10,.cone 9 6,.cone 12 6,.cone 10 8,
     .cone 8 5,.cone 7 6,.cone 10 5,.cone 7 6,.cone 13 5,.cone 10 7,
     .cone 5 4,.cone 8 6,
     .mask 19 7 1760 0x2302000010202000000,
     .cone 3 2,.cone 9 6,.cone 2 2,.cone 10 8,.cone 7 5,.cone 8 5,
     .cone 10 5,.cone 5 4]

theorem driver01Pass : Reach (driver false true) (merge 0) :=
  reach (l:=driver01Plan) (by decide +kernel) (by decide +kernel)

private def driver10Plan : List Part :=
  [.cone 3 3,.cone 8 7,.cone 13 9,.cone 8 6,.cone 8 6,.cone 9 6,
     .cone 6 6,.cone 6 5,.cone 9 6,.cone 8 6,.cone 11 6,.cone 12 5,
     .cone 7 6,.cone 9 6,.cone 8 6,.cone 9 5,
     .mask 18 7 2596 0x230020020020020200,
     .cone 15 11,.cone 9 6,.cone 8 6,.cone 7 6,.cone 12 6]

theorem driver10Pass : Reach (driver true false) (merge 1) :=
  reach (l:=driver10Plan) (by decide +kernel) (by decide +kernel)

private def driver11Plan : List Part :=
  [.cone 6 5,.cone 7 6,.cone 8 5,.cone 9 6,.cone 10 5,
     .mask 104 8 2603 0x30200200002002020000201020140020202000200200020020000200001110111010200020200200020002010010102000111111,
     .cone 6 5,.cone 8 5,.cone 7 6,.cone 8 6,.cone 7 6,.cone 8 5,
     .cone 7 6,.cone 8 5]

theorem driver11Pass : Reach (driver true true) (merge 1) :=
  reach (l:=driver11Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
