import Rule30.PentaTollEastLand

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

/-! A second decoder lands the eastern answer as an actual
three/four packet. The following low command reports it on site −1. -/
open Ivy.Bud (Stored check)

def directKeys : List Nat := [21791,140453,140453,140453,140453,140453,140453,140453,140453]
def directRoutes (i : Branch) : Two.Feedback.Control.Dense.Steps := [
  [(25,"33331"),(27,"33331"),(28,"33313"),(28,"33331"),(27,"33331"),(28,"33331"),(27,"33331"),(28,"33331"),(29,"33331")],
  [(26,"33331"),(28,"31333"),(27,"33331"),(27,"33133"),(27,"33331"),(29,"33331"),(31,"33313"),(32,"33313"),(33,"33331")],
  [(23,"33331"),(23,"13333"),(21,"33331"),(21,"33331"),(22,"33331"),(24,"33331"),(26,"33331"),(22,"33331"),(23,"33331")],
  [(23,"31333"),(23,"33331"),(24,"33331"),(23,"33313"),(23,"31333"),(24,"33331"),(26,"33331"),(22,"33331"),(23,"33331")],
  [(26,"33331"),(25,"31333"),(25,"33133"),(29,"33133"),(27,"33313"),(27,"33331"),(28,"33331"),(29,"33331"),(31,"33331")],
  [(23,"33331"),(21,"33133"),(21,"33133"),(20,"13333"),(21,"33313"),(24,"33331"),(26,"33331"),(22,"33331"),(23,"33331")]][i.val]!

def paths (direct : Bool) := if direct then directKeys else keys
def packetFor (direct : Bool) (i : Branch) : State :=
  if direct then (if i=0 then 3 else 4) else destination i

theorem count (direct : Bool) : (paths direct).length=9 := by cases direct <;> rfl

theorem directGuard : directKeys.all Holly.guard=true := by
  have a : Holly.guard 140453=true := (List.all_eq_true.mp shield) _ (by decide)
  have b : Holly.guard 21791=true := by decide +kernel
  simp [directKeys,a,b]

theorem protectedKeys (direct : Bool) : (paths direct).all Holly.guard=true := by
  cases direct
  · exact shield
  exact directGuard

set_option maxHeartbeats 60000000 in
theorem directInbound (i : Branch) :
    check 8 (packet (packetFor true i)) directKeys (directRoutes i) 24 (message i)=true := by
  decide +revert +kernel

theorem returnedPacket {direct : Bool} {x y : Row} {i : Branch}
    (h : Stored x (Holly.batch (paths direct) y) 24 (message i)) :
    Held (Recurrent.frame x 9) y (packetFor direct i) := by
  cases direct
  · exact land h
  have v := Holly.route directGuard h (directInbound i)
  exact ⟨v.base,v.word⟩

end Rule30.Penta.Toll.East
