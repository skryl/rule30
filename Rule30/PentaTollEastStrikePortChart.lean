import Rule30.PentaTollEastStrikePortGate

namespace Rule30.Penta.Toll.East.StrikePort
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def count (i : Digit) : Nat := [8,10,7,10][i.val]!
def word (i : Digit) := evolve (join 1 19 89832 (code i)) 13
def firstPath (i : Digit) : Two.Feedback.Control.Dense.Steps :=
  [(count i,["33313","31333","33331","13333"][i.val]!)]
def tailPath (i : Digit) : Two.Feedback.Control.Dense.Steps := [
  [(8,"33133"),(10,"33331"),(12,"33133"),(11,"33331"),(11,"33133"),(12,"31333")],
  [(9,"1131331"),(12,"33133"),(14,"33331"),(15,"33331"),(16,"13333"),(17,"33331")],
  [(8,"33133"),(10,"33331"),(12,"33133"),(11,"33331"),(11,"33133"),(12,"31333")],
  [(9,"1131331"),(12,"33133"),(14,"33331"),(15,"33331"),(16,"13333"),(17,"33331")]][i.val]!

theorem paths (i : Digit) :
    Ivy.Bud.check (count i) (word i) [89832] (firstPath i) 8 (code i)=true ∧
    Ivy.Bud.check (Holly.width (Strike.image 0 (high i))) (Holly.data (Strike.image 0 (high i)))
      (13682::Strike.second) (tailPath i) (count i) (word i)=true :=
  by decide +revert +kernel

theorem actual (i : Digit) :
    (code i).testBit 5=high i ∧ 5≤count i ∧
    (evolve (join 1 19 13682 (word i)) 6).testBit 11=high i :=
  by decide +revert +kernel

end Rule30.Penta.Toll.East.StrikePort
