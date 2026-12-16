import Rule30.HiddenTileHollyFourStationIn

/-! A single steering command and a second conversion command
return all five possible ring results to Holly's packet alphabet. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station
open Recurrent (frame frame_add)
open Ivy.Bud (check)
open Two.Feedback.Control.Dense (Steps)

def afterN := decode 289 0xa192cff289c7b78f2915661d2ac8172246b064e77b1d6088f0d5a1afb6305c1e56551b2538c73a40dc83c416fe16dba567cb30
def afterC := decode 297 0x1cc191fde98d7378de3aa04d1705ac343da5b85c92e6c587a3eaec83a5deac0c194c51545ad4790f8d0575f5633957caa32390011
def afterGate (op : Op) := if op then afterC else afterN
def lastPart := Fifo.spins 2++[334865]++Fifo.spins 18++[8514]++List.replicate 6 327684
def routeOut (i : Value) : Value := [6,3,4,5,7,0,1,2][i.val]!
def next (op : Op) (i : Value) : Value :=
  (if op then [2,0,4,1,4,3,1,0] else [3,0,4,1,4,2,1,0])[i.val]!
def edited (i : Value) : Value := if i=0 then 5 else i
private def lastPath (i : Value) : Steps := [
  [(30,"33331"),(29,"33133"),(29,"33331"),(29,"3311311"),(30,"33313"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"33331"),(29,"33133"),(29,"33331"),(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"33133"),(30,"31333"),(30,"33133"),(30,"33331"),(30,"33313"),(30,"33313")],
  [(30,"33331"),(30,"33313"),(30,"33313"),(28,"33331"),(26,"33331"),(28,"31333"),(30,"33331"),(29,"33313"),(27,"33331"),(29,"31333"),(29,"33331"),(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"13333"),(28,"33331"),(28,"33331"),(25,"31333"),(28,"33331"),(30,"33313"),(28,"33331")],
  [(30,"13333"),(30,"33313"),(30,"33331"),(30,"33331"),(30,"33331"),(27,"33313"),(30,"33313"),(29,"33331"),(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"33331"),(28,"33331"),(29,"33313"),(30,"33313"),(25,"33331"),(24,"33331"),(25,"13333")],
  [(30,"33313"),(30,"33331"),(30,"33331"),(30,"33133"),(26,"33331"),(30,"31333"),(29,"33313"),(27,"33331"),(29,"31333"),(29,"33331"),(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33313"),(26,"33133"),(28,"33331"),(30,"33313"),(28,"33331"),(30,"33313")],
  [(29,"33331"),(30,"33313"),(30,"33331"),(30,"33331"),(30,"33331"),(30,"33331"),(29,"1131133"),(30,"33313"),(30,"33331"),(29,"33313"),(30,"31333"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"33331"),(29,"33133"),(29,"33331"),(30,"33313"),(30,"33331"),(30,"33133"),(27,"33331"),(27,"33313"),(25,"33331"),(25,"33331"),(25,"33331")],
  [],
  [],
  []][i.val]!

set_option maxRecDepth 16000
set_option maxHeartbeats 160000000

theorem afterCost (op : Op) : cost (afterGate op)=if op then 297 else 289 := by
  decide +revert +kernel

theorem afterAction (i : Value) (op : Op) :
    apply (afterGate op) (entry (routeOut i))=entry i := by decide +revert +kernel

theorem total (op : Op) : Ring.cost op+28+cost (afterGate op)=425 := by
  rw [afterCost];cases op <;> decide

theorem outSafe : lastPart.all guard=true := by
  have h : guard 431285=true := by have z:=advanceSafe;simpa [advance] using z
  have j : guard 334865=true := by decide +kernel
  have k : guard 8514=true := by decide +kernel
  simp [lastPart,Fifo.spins,Tally.guardSpin,h,j,k]

theorem checkLast (i : Value) (l : i.val<5) :
    check (width (entry (routeOut i))) (data (entry (routeOut i))) lastPart (lastPath i)
      (span (Ring.code (items i))) (shell (Ring.code (items i)))=true := by
  decide +revert +kernel

theorem routed (op : Op) (i : Value) :
    Ring.turn op (items i)=items (next op i) ∧ (next op i).val<5 := by
  decide +revert +kernel

theorem adjusted (i : Value) : Ring.change (items i)=items (edited i) := by
  decide +revert +kernel

theorem emit {x y : Row} {i : Value} (l : i.val<5)
    (h : Ring.Stored x (batch lastPart y) (items i)) :
    Packet (frame x 28) y (routeOut i) := route outSafe h (checkLast i l)

end Rule30.HiddenTile.Holly.Home.Four.Station
