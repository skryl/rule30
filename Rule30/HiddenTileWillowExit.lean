import Rule30.HiddenTileWillowEnter

/-! The one-site choice retains four distinct old states on each branch. -/
namespace Rule30.HiddenTile.Willow
open Two.Feedback
open Two.Feedback.Control
open Two.Feedback.Five (packet State Held)
open Routing.Op (LeftEq)
open Recurrent (frame)

private def plans (b : Bool) (i : Slot) : Dense.Steps := [
  [(8,"33133"),(7,"13333"),(6,"33331"),(9,"33313")],
  [(9,"33331"),(6,"33331"),(9,"33313"),(8,"33133")],
  [(8,"33331"),(9,"33313"),(8,"33133"),(8,"33331")],
  [(10,"33331"),(8,"33331"),(10,"33331"),(10,"33313")],
  [(8,"33133"),(9,"33313"),(8,"33133"),(8,"33331")],
  [(9,"33331"),(8,"33133"),(8,"33331"),(10,"33331")],
  [(8,"33331"),(10,"33331"),(10,"33313"),(12,"31333")],
  [(10,"33331"),(11,"33331"),(12,"31333"),(12,"33331")]][4*b.toNat+i.val]!

set_option maxHeartbeats 5000000 in
private theorem checked (b : Bool) (i : Slot) :
    Five.check ((result b) i) (trail b) (plans b i) 8 (packet (held i))=true := by
  decide +revert

theorem exit {x y : Row} {b : Bool} {i : Slot}
    (g : Held x (Dense.load (trail b) y) (held i)) : Held (frame x 4) y ((result b) i) := by
  have p := Five.run_all (ps:=plans b i) (y:=y) (trail.safe b) g.base g.data (checked b i)
  rwa [show (trail b).length=4 by cases b <;> rfl] at p

end Rule30.HiddenTile.Willow
