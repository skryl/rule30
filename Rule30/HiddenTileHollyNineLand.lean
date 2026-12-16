import Rule30.HiddenTileHollyNineEdge

/-! Nine messages convert to nine different register phases in
five commands. All nine use the same western continuation. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Ivy.Bud (Stored check)
open Recurrent (frame)

def land := 296896::List.replicate 4 327684
def message (i : Phase) : Nat := [3192531,16355134,5588928,16308430,15509944,11649211,14860555,12249271,13543212][i.val]!
def arrive (i : Phase) : Phase := [6,2,0,8,7,3,1,5,4][i.val]!
private def inPlan (i : Phase) : Two.Feedback.Control.Dense.Steps := [
  [(24,"33331"),(25,"33331"),(28,"31333"),(30,"31333"),(30,"33133")],
  [(23,"33313"),(23,"33313"),(23,"31333"),(20,"33331"),(21,"33133")],
  [(28,"33331"),(27,"33313"),(29,"31333"),(29,"13333"),(27,"33331")],
  [(25,"33313"),(25,"33313"),(27,"33331"),(29,"31333"),(30,"33133")],
  [(26,"33331"),(25,"33313"),(27,"31333"),(28,"31333"),(27,"33331")],
  [(25,"3131131"),(24,"33331"),(23,"33331"),(24,"33331"),(21,"33313")],
  [(26,"33313"),(27,"33133"),(27,"33313"),(27,"33331"),(29,"13333")],
  [(22,"33331"),(23,"31333"),(23,"33313"),(24,"1313311"),(24,"33331")],
  [(26,"13333"),(26,"33313"),(28,"33331"),(28,"33331"),(28,"33133")]][i.val]!

set_option maxRecDepth 6500
set_option maxHeartbeats 70000000

theorem injective (i k : Phase) : arrive i=arrive k ↔ i=k := by decide +revert +kernel

theorem incoming : land.all guard=true := by
  have h : guard 327684=true := by
    have a := Holly.safe 0
    change (guard 327684 && true)=true at a
    simpa using a
  have t : guard 296896=true := by decide +kernel
  simp [land,t,h]

private theorem inTest (i : Phase) :
    check (width (arrive i)) (data (arrive i)) land (inPlan i) 24 (message i)=true := by
  decide +revert +kernel

theorem landed {x y : Row} {i : Phase} (g : Stored x (batch land y) 24 (message i)) :
    Held (frame x 5) y (arrive i) :=
  Holly.route incoming g (inTest i)

end Rule30.HiddenTile.Holly.Home.Nine
