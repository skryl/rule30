import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def start0Plan : List Part :=
    [.cone 3 3,.cone 7 6,.cone 8 5,.cone 8 6,.cone 8 6,.cone 12 5,
     .cone 7 6,.cone 14 5,.cone 8 6,.cone 11 6,
     .mask 22 6 2416 0x2301101110200000200200,
     .cone 4 2]

theorem start0Pass : Reach (entry (.probe false false) false) (spot (.probe false false) 112 2410) :=
  reach (l:=start0Plan) (by decide +kernel) (by decide +kernel)

private def forced0Plan : List Part :=
    [.cone 11 6,.cone 10 6,.cone 12 6,.cone 10 6,.cone 15 5,.cone 8 6]

theorem forced0Pass : Reach (forced (.probe false false)) (spot (.probe false false) 112 2410) :=
  reach (l:=forced0Plan) (by decide +kernel) (by decide +kernel)

private def start1Plan : List Part :=
    [.cone 3 3,.cone 7 6,.cone 8 5,.cone 8 6,.cone 8 6,.cone 12 5,
     .cone 7 6,.cone 14 5,.cone 8 6,.cone 11 6,
     .mask 22 6 2416 0x2301101110200000200200,
     .cone 4 2]

theorem start1Pass : Reach (entry (.probe false true) false) (spot (.probe false true) 112 2410) :=
  reach (l:=start1Plan) (by decide +kernel) (by decide +kernel)

private def forced1Plan : List Part :=
    [.cone 11 6,.cone 10 6,.cone 12 6,.cone 10 6,.cone 15 5,.cone 8 6]

theorem forced1Pass : Reach (forced (.probe false true)) (spot (.probe false true) 112 2410) :=
  reach (l:=forced1Plan) (by decide +kernel) (by decide +kernel)

private def start2Plan : List Part :=
    [.cone 3 3,.cone 7 6,.cone 8 5,.cone 8 6,.cone 8 6,.cone 12 5,
     .cone 7 6,.cone 14 5,.cone 8 6,.cone 11 6,
     .mask 22 6 2416 0x2301101110200000200200,
     .cone 4 2]

theorem start2Pass : Reach (entry (.probe true false) false) (spot (.probe true false) 112 2410) :=
  reach (l:=start2Plan) (by decide +kernel) (by decide +kernel)

private def forced2Plan : List Part :=
    [.cone 11 6,.cone 10 6,.cone 12 6,.cone 10 6,.cone 15 5,.cone 8 6]

theorem forced2Pass : Reach (forced (.probe true false)) (spot (.probe true false) 112 2410) :=
  reach (l:=forced2Plan) (by decide +kernel) (by decide +kernel)

private def start3Plan : List Part :=
    [.cone 3 3,.cone 7 6,.cone 8 5,.cone 8 6,.cone 8 6,.cone 12 5,
     .cone 7 6,.cone 14 5,.cone 8 6,.cone 11 6,
     .mask 22 6 2416 0x2301101110200000200200,
     .cone 4 2]

theorem start3Pass : Reach (entry (.probe true true) false) (spot (.probe true true) 112 2410) :=
  reach (l:=start3Plan) (by decide +kernel) (by decide +kernel)

private def forced3Plan : List Part :=
    [.cone 11 6,.cone 10 6,.cone 12 6,.cone 10 6,.cone 15 5,.cone 8 6]

theorem forced3Pass : Reach (forced (.probe true true)) (spot (.probe true true) 112 2410) :=
  reach (l:=forced3Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
