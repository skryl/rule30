import Rule30.DoubleTapeQuadSelect

/-!
An arbitrary function on four states implemented by the common
return decoder. No payload commands are needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
open Two.Feedback

def table (f : State → State) : Loop where
  device := Five.Device.skip
  decode s := [f 2,f 3,f 1,f 0,0][s.val]!

theorem table_next (f : State → State) (q : State) :
    (table f).next q=f q := by
  rcases cases4 q with rfl|rfl|rfl|rfl <;> rfl

theorem table_period (f : State → State) : (table f).period=3330 := rfl

theorem transfer {f : State → State} {q : State} {x y : Row}
    (l : Down x ((table f).make y)) (h : Mode x q) :
    Down (run x 3330) y ∧ Mode (run x 3330) (f q) := by
  have t := (Loop.send (p:=table f) l h).2
  rwa [table_next,table_period] at t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
