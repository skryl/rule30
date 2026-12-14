import Rule30.Quad.GliderChoiceLayout

/-! Finite crossing witnesses for the timed lookup. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def meter00Plan : List Part :=
  [.cone 9 7,.cone 15 6,.cone 14 4]

theorem meter00Pass : Reach (meter false false) (merge 2) :=
  reach (l:=meter00Plan) (by decide +kernel) (by decide +kernel)

private def meter01Plan : List Part :=
  [.cone 8 5,.cone 18 5,.cone 12 4]

theorem meter01Pass : Reach (meter true false) (merge 2) :=
  reach (l:=meter01Plan) (by decide +kernel) (by decide +kernel)

private def meter10Plan : List Part :=
  [.cone 3 3,.cone 8 7,.cone 13 9,.cone 10 5,.cone 7 6,.cone 8 5,
     .cone 12 5,.cone 8 6,.cone 8 6,.cone 8 6,.cone 10 5,
     .mask 20 8 3645 0x20150020200020000000,
     .cone 11 5,.cone 7 4,.cone 6 5,
     .mask 75 10 3511 0x301110150002000001010002023020020020000200000002011020002001110110200201100,
     .cone 8 5,.cone 7 6,.cone 7 5,.cone 8 5,.cone 7 5,.cone 8 6,
     .cone 7 7,.cone 7 6,.cone 11 6,
     .mask 62 10 3343 0x63002002020020002000020002020002000020020010201102020010200200]

theorem meter10Pass : Reach (meter false true) (merge 3) :=
  reach (l:=meter10Plan) (by decide +kernel) (by decide +kernel)

private def meter11Plan : List Part :=
  [.cone 6 5,.cone 7 6,.cone 9 6,.cone 9 6,.cone 13 5,.cone 11 9,
     .cone 10 7,.cone 13 10,.cone 8 4,.cone 13 11,.cone 10 6,.cone 12 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 10 6,.cone 11 5,.cone 10 6,
     .cone 11 10,.cone 8 6,.cone 8 6,.cone 11 5,.cone 7 6,.cone 8 8,
     .cone 5 4,.cone 8 8,.cone 7 6,.cone 6 4,.cone 13 8,.cone 9 6,
     .cone 7 6,.cone 7 6,.cone 8 6,.cone 12 6,.cone 9 6,.cone 12 6,
     .cone 12 6]

theorem meter11Pass : Reach (meter true true) (merge 3) :=
  reach (l:=meter11Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
