import Rule30.DoubleTapePentRadixTripleSimulation

/-! One literal with a noninjective action. It has six distinct
pairs of images for combinations of old occupancy and first write.
Only the fixed command following the bit differs from Tally. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift.Cell
open Ivy.Bud (check)
open Two.Feedback.Control.Dense (Steps)
open Tally (keyBit shell span guardBit guardSpin safeFirst firstPath)

def second (v : Bool) := keyBit v::10131::List.replicate 5 327684
def gate (v : Bool) (y : Row) := batch Tally.first (batch (second v) y)
def target (i : Value) (v : Bool) : Value := [0,3,1,2,2,6,2,2,4,0,4,1,6,0,4,4][2*i.val+v.toNat]!

private def plans (i : Value) (v : Bool) : Steps := [
  [(20,"33313"),(22,"13333"),(25,"31333"),(24,"1133311"),(24,"13333"),(25,"33313"),(27,"13333")],
  [(20,"33313"),(20,"13333"),(18,"13333"),(19,"13333"),(21,"13333"),(19,"33331"),(20,"31333")],
  [(23,"13333"),(22,"13333"),(24,"13333"),(26,"13333"),(23,"1131133"),(22,"13333"),(19,"33331")],
  [(23,"13333"),(21,"13333"),(21,"31333"),(23,"33133"),(23,"13333"),(25,"13333"),(23,"13333")],
  [(20,"13333"),(17,"13333"),(13,"13333"),(16,"13333"),(14,"13333"),(16,"13333"),(18,"33331")],
  [(20,"13333"),(17,"13333"),(13,"31333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133")],
  [(21,"13333"),(22,"13333"),(20,"31333"),(23,"13333"),(23,"13333"),(25,"13333"),(23,"13333")],
  [(21,"13333"),(22,"13333"),(20,"13333"),(21,"13333"),(22,"13333"),(20,"13333"),(23,"13333")],
  [(23,"1331131"),(21,"13333"),(20,"31333"),(20,"13333"),(21,"13333"),(22,"13333"),(23,"13333")],
  [(23,"1331131"),(21,"33331"),(23,"13333"),(23,"13333"),(22,"13333"),(25,"31333"),(23,"1331131")],
  [(23,"13333"),(24,"33331"),(28,"33313"),(32,"31333"),(29,"13333"),(31,"33313"),(31,"31333")],
  [(23,"13333"),(24,"13333"),(25,"13333"),(27,"13333"),(29,"33331"),(30,"13333"),(30,"13333")],
  [(25,"13333"),(24,"13333"),(25,"13333"),(27,"13333"),(24,"13333"),(25,"33133"),(24,"33331")],
  [(25,"13333"),(25,"33331"),(26,"33133"),(25,"33313"),(26,"33133"),(27,"13333"),(28,"13333")],
  [(22,"13333"),(22,"13333"),(20,"31333"),(21,"13333"),(20,"13333"),(18,"13333"),(17,"33133")],
  [(22,"13333"),(22,"13333"),(24,"13333"),(24,"33133"),(23,"13333"),(23,"33331"),(25,"13333")]][2*i.val+v.toNat]!

set_option maxRecDepth 7000
set_option maxHeartbeats 140000000

theorem safeSecond (v : Bool) : (second v).all guard=true := by
  have q : guard 10131=true := by decide +kernel
  simp [second,guardBit,q,guardSpin]

theorem secondPath (i : Value) (v : Bool) :
    check (width (entry (target i v))) (data (entry (target i v))) (second v) (plans i v)
      (span i) (shell i)=true := by decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift.Cell
