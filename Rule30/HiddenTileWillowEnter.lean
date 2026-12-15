import Rule30.HiddenTileWillowCommands

/-! A common permutation places all four old register values at the command. -/
namespace Rule30.HiddenTile.Willow
open Two.Feedback
open Two.Feedback.Control
open Two.Feedback.Five (packet State Held)
open Routing.Op (LeftEq)
open Recurrent (frame)

private def plans (b : Bool) (i : Slot) : Dense.Steps := [
  [(10,"33313"),(9,"33331"),(9,"33331"),(9,"33133"),(9,"1133311"),(11,"33331"),(12,"33133"),(11,"33331")],
  [(8,"1133311"),(10,"13333"),(11,"33133"),(12,"33133"),(13,"33313"),(13,"33331"),(15,"33331"),(12,"33331")],
  [(9,"33313"),(9,"33331"),(12,"31333"),(9,"33331"),(11,"13333"),(14,"33313"),(11,"33331"),(12,"13333")],
  [(10,"33331"),(10,"33331"),(8,"33313"),(11,"33313"),(12,"33331"),(11,"33133"),(14,"33331"),(12,"33331")],
  [(10,"31333"),(12,"33331"),(12,"33331"),(13,"33331"),(13,"33331"),(13,"31333"),(14,"33313"),(15,"13333")],
  [(8,"33313"),(9,"31333"),(10,"33313"),(10,"33313"),(8,"33331"),(8,"33313"),(10,"31333"),(12,"13333")],
  [(9,"33331"),(11,"33313"),(10,"33331"),(11,"33313"),(11,"33331"),(10,"33331"),(9,"33331"),(10,"33331")],
  [(10,"31333"),(13,"33313"),(13,"33331"),(14,"33331"),(16,"33331"),(18,"33331"),(21,"31333"),(22,"33331")]][4*b.toNat+i.val]!

set_option maxHeartbeats 5000000 in
private theorem checked (b : Bool) (i : Slot) :
    Five.check (held i) (lead b) (plans b i) 8 (packet (encode i))=true := by
  decide +revert +kernel

theorem enter {x y : Row} {b : Bool} {i : Slot}
    (g : Held x (Dense.load (lead b) y) (encode i)) : Held (frame x 8) y (held i) := by
  have p := Five.run_all (ps:=plans b i) (y:=y) (lead.safe b) g.base g.data (checked b i)
  rwa [show (lead b).length=8 by cases b <;> rfl] at p

end Rule30.HiddenTile.Willow
