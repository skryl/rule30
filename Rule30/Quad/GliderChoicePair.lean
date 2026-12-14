import Rule30.Quad.GliderChoiceWindow

/-! Kernel checks for the selected write and its use. -/
namespace Rule30.Quad.Glider.Choice
open Table (Part Reach reach)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def pair0Plan : List Part :=
  [.cone 3 3,.cone 7 6,.cone 8 5,.cone 8 6,.cone 8 6]

theorem pair0Pass : Reach (Table.begin true false false) (edge false) :=
  reach (l:=pair0Plan) (by decide +kernel) (by decide +kernel)

private def back0Plan : List Part :=
  [.cone 7 1]

theorem back0Pass : Reach (edge false) (restored false) :=
  reach (l:=back0Plan) (by decide +kernel) (by decide +kernel)

private def pair1Plan : List Part :=
  [.cone 8 7,.cone 9 5,.cone 7 6,.cone 10 6]

theorem pair1Pass : Reach (Table.begin true false true) (edge true) :=
  reach (l:=pair1Plan) (by decide +kernel) (by decide +kernel)

private def back1Plan : List Part :=
  [.cone 7 1]

theorem back1Pass : Reach (edge true) (restored true) :=
  reach (l:=back1Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Choice
