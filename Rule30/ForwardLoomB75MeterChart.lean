import Rule30.HiddenTileHollyNineExample

namespace Rule30.ForwardLoom.B75.Meter
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Ivy.Bud (check)

def code (pulse : Bool) : Nat := if pulse then 55093 else 120629
def commands (pulse : Bool) := code pulse :: List.replicate 4 327684
def image (pulse : Bool) (i : Phase) : Phase :=
  if pulse then 2 else [5,3,2,8,4,2,0,6,2][i.val]!

def paths (pulse : Bool) (i : Phase) : Two.Feedback.Control.Dense.Steps := [
  [(10,"13333"),(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333")],
  [(9,"33313"),(9,"13333"),(11,"33331"),(10,"13333"),(12,"13333")],
  [(10,"13333"),(10,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(11,"33313"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333")],
  [(9,"31333"),(10,"13333"),(10,"33331"),(11,"13333"),(14,"13333")],
  [(10,"31333"),(12,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(14,"31333"),(14,"13333"),(14,"33331"),(14,"13333"),(12,"13333")],
  [(11,"31333"),(13,"31333"),(11,"13333"),(11,"13333"),(12,"13333")],
  [(12,"31333"),(12,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(8,"13333"),(10,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(10,"13333"),(10,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(11,"13333"),(12,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(12,"13333"),(12,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(10,"31333"),(12,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(9,"31333"),(10,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(11,"31333"),(10,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(9,"31333"),(10,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(12,"31333"),(14,"31333"),(16,"31333"),(16,"31333"),(14,"13333")]][9*pulse.toNat+i.val]!

set_option maxRecDepth 4000
set_option maxHeartbeats 100000000

theorem codesGuard (pulse : Bool) : guard (code pulse)=true := by
  decide +revert +kernel

theorem commandsGuard (pulse : Bool) : (commands pulse).all guard=true := by
  have s : guard 327684=true := by
    have h := Holly.safe 0
    change (guard 327684 && true)=true at h
    simpa using h
  simp [commands,codesGuard,s]

theorem pathsCheck (pulse : Bool) (i : Phase) :
    check (width (image pulse i)) (data (image pulse i))
      (commands pulse) (paths pulse i) (width i) (data i)=true := by decide +revert +kernel

theorem bits (pulse : Bool) (i : Fin 19) : (code pulse).testBit i.val=
    (if i.val=16 then !pulse else (code false).testBit i.val) := by decide +revert +kernel

theorem tracePair (i : Phase) (pulse : Bool) (t : Fin 13) (k : Fin 2) :
    (evolve (join 1 19 (code pulse) (data i)) t.val).testBit k.val=
    (evolve (join 1 19 (code false) (data i)) t.val).testBit k.val := by
  decide +revert +kernel

end Rule30.ForwardLoom.B75.Meter
