import Rule30.Quad.GliderTallyLayout

/-! Finite crossing witnesses for the counter records. -/
namespace Rule30.Quad.Glider.Tally
open Table

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def reply00Plan : List Part :=
    [.cone 14 5,.cone 7 6,.cone 11 5,.cone 11 5,.cone 11 5,.cone 13 5]

theorem reply00Pass : Reach (resetAt (.probe false false) 1223 false false) (resultAt (.probe false false) 1223 false false) :=
  reach (l:=reply00Plan) (by decide +kernel) (by decide +kernel)

private def reply01Plan : List Part :=
    [.cone 12 5,.cone 15 5,.cone 13 6,.cone 14 6,.cone 13 6]

theorem reply01Pass : Reach (resetAt (.probe false false) 1223 false true) (resultAt (.probe false false) 1223 false true) :=
  reach (l:=reply01Plan) (by decide +kernel) (by decide +kernel)

private def reply02Plan : List Part :=
    [.cone 14 5,.cone 7 6,.cone 11 5,.cone 11 5,.cone 12 5,.cone 12 5]

theorem reply02Pass : Reach (resetAt (.probe false false) 1223 true false) (resultAt (.probe false false) 1223 true false) :=
  reach (l:=reply02Plan) (by decide +kernel) (by decide +kernel)

private def reply03Plan : List Part :=
    [.cone 10 5,.cone 10 5,.cone 8 5,.cone 15 5,.cone 10 5,.cone 14 5]

theorem reply03Pass : Reach (resetAt (.probe false false) 1223 true true) (resultAt (.probe false false) 1223 true true) :=
  reach (l:=reply03Plan) (by decide +kernel) (by decide +kernel)

private def reply10Plan : List Part :=
    [.cone 8 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 9 5,.cone 12 5,
     .cone 15 5]

theorem reply10Pass : Reach (resetAt (.probe false true) 1210 false false) (resultAt (.probe false true) 1210 false false) :=
  reach (l:=reply10Plan) (by decide +kernel) (by decide +kernel)

private def reply11Plan : List Part :=
    [.cone 8 6,.cone 7 6,.cone 10 5,.cone 7 6,.cone 8 5,.cone 9 5,
     .cone 18 4]

theorem reply11Pass : Reach (resetAt (.probe false true) 1210 false true) (resultAt (.probe false true) 1210 false true) :=
  reach (l:=reply11Plan) (by decide +kernel) (by decide +kernel)

private def reply12Plan : List Part :=
    [.cone 8 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 9 5,.cone 12 5,
     .cone 15 5]

theorem reply12Pass : Reach (resetAt (.probe false true) 1210 true false) (resultAt (.probe false true) 1210 true false) :=
  reach (l:=reply12Plan) (by decide +kernel) (by decide +kernel)

private def reply13Plan : List Part :=
    [.cone 8 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 12 5,.cone 14 5,
     .cone 10 5]

theorem reply13Pass : Reach (resetAt (.probe false true) 1210 true true) (resultAt (.probe false true) 1210 true true) :=
  reach (l:=reply13Plan) (by decide +kernel) (by decide +kernel)

private def reply20Plan : List Part :=
    [.cone 7 5,.cone 6 5,.cone 16 11,.cone 9 5,.cone 7 5,.cone 7 5,
     .cone 15 5]

theorem reply20Pass : Reach (resetAt (.probe true false) 1206 false false) (resultAt (.probe true false) 1206 false false) :=
  reach (l:=reply20Plan) (by decide +kernel) (by decide +kernel)

private def reply22Plan : List Part :=
    [.cone 7 6,.cone 11 6,.cone 10 6,.cone 15 5,.cone 7 6,.cone 11 6,
     .cone 6 6]

theorem reply22Pass : Reach (resetAt (.probe true false) 1206 true false) (resultAt (.probe true false) 1206 true false) :=
  reach (l:=reply22Plan) (by decide +kernel) (by decide +kernel)

private def reply23Plan : List Part :=
    [.cone 7 6,.cone 11 6,.cone 14 5,.cone 8 6,.cone 9 6,.cone 7 6,
     .cone 11 6]

theorem reply23Pass : Reach (resetAt (.probe true false) 1206 true true) (resultAt (.probe true false) 1206 true true) :=
  reach (l:=reply23Plan) (by decide +kernel) (by decide +kernel)

private def reply30Plan : List Part :=
    [.cone 10 5,.cone 7 6,.cone 7 6,.cone 9 6,.cone 10 5,.cone 8 6,
     .cone 9 6,.cone 7 5]

theorem reply30Pass : Reach (resetAt (.probe true true) 1202 false false) (resultAt (.probe true true) 1202 false false) :=
  reach (l:=reply30Plan) (by decide +kernel) (by decide +kernel)

private def reply31Plan : List Part :=
    [.cone 10 6,.cone 7 6,.cone 9 8,.cone 9 7,.cone 10 6,.cone 11 6,
     .cone 11 6]

theorem reply31Pass : Reach (resetAt (.probe true true) 1202 false true) (resultAt (.probe true true) 1202 false true) :=
  reach (l:=reply31Plan) (by decide +kernel) (by decide +kernel)

private def reply32Plan : List Part :=
    [.cone 10 5,.cone 7 6,.cone 6 6,.cone 10 5,.cone 11 5,.cone 8 6,
     .cone 6 6,.cone 9 6]

theorem reply32Pass : Reach (resetAt (.probe true true) 1202 true false) (resultAt (.probe true true) 1202 true false) :=
  reach (l:=reply32Plan) (by decide +kernel) (by decide +kernel)

private def reply33Plan : List Part :=
    [.cone 10 6,.cone 7 6,.cone 9 8,.cone 9 7,.cone 10 6,.cone 9 6,
     .cone 13 6]

theorem reply33Pass : Reach (resetAt (.probe true true) 1202 true true) (resultAt (.probe true true) 1202 true true) :=
  reach (l:=reply33Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Tally
