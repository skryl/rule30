import Rule30.PentaTollEastCore

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Ruler (frame)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

set_option maxHeartbeats 180000000

private theorem verified0 :
    Holly.Home.Nine.Edge.check (message 0) (duration 0) (span 0) (jam 0)
      4294967295 (steps 0)=true := by decide +kernel

private theorem verified1 :
    Holly.Home.Nine.Edge.check (message 1) (duration 1) (span 1) (jam 1)
      4294967295 (steps 1)=true := by decide +kernel

private theorem verified2 :
    Holly.Home.Nine.Edge.check (message 2) (duration 2) (span 2) (jam 2)
      4294967295 (steps 2)=true := by decide +kernel

private theorem verified3 :
    Holly.Home.Nine.Edge.check (message 3) (duration 3) (span 3) (jam 3)
      4294967295 (steps 3)=true := by decide +kernel

private theorem verified4 :
    Holly.Home.Nine.Edge.check (message 4) (duration 4) (span 4) (jam 4)
      4294967295 (steps 4)=true := by decide +kernel

private theorem verified5 :
    Holly.Home.Nine.Edge.check (message 5) (duration 5) (span 5) (jam 5)
      4294967295 (steps 5)=true := by decide +kernel

theorem verified (i : Branch) :
    Holly.Home.Nine.Edge.check (message i) (duration i) (span i) (jam i)
      4294967295 (steps i)=true := by
  rcases i with ⟨i,l⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5

end Rule30.Penta.Toll.East
