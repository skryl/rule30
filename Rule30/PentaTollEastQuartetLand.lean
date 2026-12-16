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

open Ivy.Bud (Stored check)

def keys : List Nat := [55689,140453,140453,140453,140453,140453,140453,140453,140453]
def routes (i : Digit) : Two.Feedback.Control.Dense.Steps := [
  [(25,"31333"),(24,"33331"),(21,"33331"),(21,"33133"),(20,"13333"),(21,"33313"),(24,"33331"),(26,"33331"),(22,"33331")],
  [(25,"33331"),(24,"33331"),(27,"33331"),(27,"33313"),(27,"33331"),(28,"33331"),(29,"33331"),(31,"33331"),(30,"33331")],
  [(22,"33331"),(24,"33313"),(20,"33331"),(18,"33331"),(17,"33331"),(19,"33331"),(19,"33331"),(19,"33313"),(18,"33331")],
  [(20,"33313"),(19,"33331"),(19,"33133"),(21,"33133"),(19,"33331"),(21,"33331"),(21,"33313"),(24,"33331"),(26,"33331")]][i.val]!

theorem shield : keys.all Holly.guard=true := by
  have a : Holly.guard 55689=true := by decide +kernel
  have d : Holly.guard 140453=true := by decide +kernel
  simp [keys,a,d]

set_option maxHeartbeats 60000000 in
theorem inbound (i : Digit) :
    Ivy.Bud.check 8 (packet (destination i)) keys (routes i) 24 (message i)=true := by
  decide +revert +kernel

theorem land {x y : Row} {i : Digit} (h : Stored x (Holly.batch keys y) 24 (message i)) :
    Held (Recurrent.frame x 9) y (destination i) := by
  have v := Holly.route shield h (inbound i)
  exact ⟨v.base,v.word⟩


end Rule30.Penta.Toll.East.Quartet
