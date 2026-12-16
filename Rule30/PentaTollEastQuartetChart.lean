import Rule30.PentaTollEastQuartetCore

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

private theorem verified0 :
    Holly.Home.Nine.Edge.check (message 0) 312 (span 0) (jam 0)
      4294967295 (steps 0)=true := by decide +kernel

private theorem verified1 :
    Holly.Home.Nine.Edge.check (message 1) 312 (span 1) (jam 1)
      4294967295 (steps 1)=true := by decide +kernel

private theorem verified2 :
    Holly.Home.Nine.Edge.check (message 2) 312 (span 2) (jam 2)
      4294967295 (steps 2)=true := by decide +kernel

private theorem verified3 :
    Holly.Home.Nine.Edge.check (message 3) 312 (span 3) (jam 3)
      4294967295 (steps 3)=true := by decide +kernel

theorem verified (i : Digit) :
    Holly.Home.Nine.Edge.check (message i) 312 (span i) (jam i)
      4294967295 (steps i)=true := by
  rcases i with ⟨i,l⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3

end Rule30.Penta.Toll.East.Quartet
