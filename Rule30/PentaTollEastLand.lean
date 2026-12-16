import Rule30.PentaTollEastReceive

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! Nine controls deliver the newly selected packet to Toll.
All six branches consume the same control cells. -/
open Ivy.Bud (Stored check)

def keys : List Nat := [171820,327684,327684,327684,327684,327684,327684,317125,140453]
def routes (i : Branch) : Two.Feedback.Control.Dense.Steps := [
  [(25,"33331"),(28,"33313"),(28,"3113311"),(26,"13333"),(25,"33331"),(25,"33331"),(23,"3131131"),(20,"33313"),(20,"33331")],
  [(26,"33331"),(26,"33331"),(29,"33313"),(30,"33331"),(32,"33331"),(34,"13333"),(35,"33313"),(32,"33331"),(32,"33331")],
  [(23,"33331"),(22,"33331"),(25,"31333"),(27,"33133"),(28,"33133"),(30,"33313"),(31,"33313"),(29,"33313"),(30,"33313")],
  [(23,"31333"),(23,"33313"),(25,"33331"),(28,"33331"),(27,"33133"),(29,"33313"),(29,"33313"),(29,"33331"),(30,"33133")],
  [(26,"33331"),(25,"33133"),(25,"33331"),(25,"33331"),(28,"33133"),(31,"33313"),(32,"13333"),(34,"33133"),(35,"33331")],
  [(23,"33331"),(26,"33313"),(25,"33331"),(23,"33331"),(24,"33331"),(27,"31333"),(29,"33133"),(33,"33331"),(34,"33331")]][i.val]!

theorem shield : keys.all Holly.guard=true := by
  have a : Holly.guard 327684=true := by
    have v := Holly.safe 0
    change ([327684].all Holly.guard)=true at v
    simpa using v
  have b : Holly.guard 171820=true := by decide +kernel
  have c : Holly.guard 317125=true := by decide +kernel
  have d : Holly.guard 140453=true := by decide +kernel
  simp [keys,a,b,c,d]

set_option maxHeartbeats 60000000 in
theorem inbound (i : Branch) :
    check 8 (packet (destination i)) keys (routes i) 24 (message i)=true := by
  decide +revert +kernel

theorem land {x y : Row} {i : Branch} (h : Stored x (Holly.batch keys y) 24 (message i)) :
    Held (Recurrent.frame x 9) y (destination i) := by
  have v := Holly.route shield h (inbound i)
  exact ⟨v.base,v.word⟩

end Rule30.Penta.Toll.East
