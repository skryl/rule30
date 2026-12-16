import Rule30.HiddenTileHollyNineInstall

/-! The same receiver accepts a second landing. It permutes the nine
outputs with opposite parity, allowing permutations of either sign at
a common deadline. No phase selector is read from the outside. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Ivy.Bud (Stored check)
open Recurrent (frame)

def second := [63118,7923]++List.replicate 4 327684
def alternate (i : Phase) : Phase := [8,4,2,7,5,3,0,1,6][i.val]!
private def otherPlan (i : Phase) : Two.Feedback.Control.Dense.Steps := [
  [(24,"33331"),(25,"33331"),(26,"33331"),(25,"33331"),(27,"33313"),(30,"33133")],
  [(23,"33313"),(25,"33331"),(26,"33331"),(26,"33313"),(28,"13333"),(29,"33313")],
  [(28,"33331"),(28,"33331"),(28,"33133"),(28,"33331"),(28,"33331"),(29,"33313")],
  [(25,"33313"),(28,"33313"),(27,"33331"),(24,"33331"),(24,"33331"),(26,"33331")],
  [(26,"33331"),(26,"33331"),(29,"33331"),(31,"31333"),(34,"31333"),(35,"33331")],
  [(25,"3131131"),(27,"33133"),(25,"33331"),(25,"33133"),(25,"31333"),(25,"33313")],
  [(26,"33313"),(25,"33331"),(25,"33331"),(24,"33331"),(25,"31333"),(25,"33331")],
  [(22,"33331"),(20,"33331"),(18,"33331"),(17,"33331"),(18,"33331"),(15,"1133311")],
  [(26,"13333"),(28,"33331"),(28,"33133"),(30,"33133"),(31,"33313"),(29,"33313")]][i.val]!

set_option maxRecDepth 6500
set_option maxHeartbeats 70000000

theorem alternate.inj (i k : Phase) : alternate i=alternate k ↔ i=k := by decide +revert +kernel

theorem second.safe : second.all guard=true := by
  have h : guard 327684=true := by
    have a := Holly.safe 0
    change (guard 327684 && true)=true at a
    simpa using a
  have a : guard 63118=true := by decide +kernel
  have b : guard 7923=true := by decide +kernel
  simp [second,a,b,h]

private theorem otherTest (i : Phase) :
    check (width (alternate i)) (data (alternate i)) second (otherPlan i) 24 (message i)=true := by
  decide +revert +kernel

def landing (b : Bool) := if b then second else land
def landedPhase (b : Bool) := if b then alternate else arrive

theorem landing.safe (b : Bool) : (landing b).all guard=true := by
  cases b
  · exact incoming
  exact second.safe

theorem receipt (b : Bool) {x y : Row} {i : Phase}
    (g : Stored x (batch (landing b) y) 24 (message i)) :
    Held (frame x (landing b).length) y (landedPhase b i) := by
  cases b
  · exact landed g
  exact Holly.route second.safe g (otherTest i)

end Rule30.HiddenTile.Holly.Home.Nine
