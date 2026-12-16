import Rule30.ForwardLoomB75StrikeAlarm
import Rule30.TrackChimeHalt

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Rule30.Packet (evolve)
open Plan.Packed (join)
open Ivy.Bud (check)
open Stride (parse elapsed checkSteps)
open Two.Feedback.Control.Dense (Steps)

abbrev Label := Fin 4
def packet (m : Label) : Phase := [5,6,8,1][m.val]!
def image (m : Label) (pulse : Bool) : Phase :=
  [4,0,6,3,2,1,5,8][4*pulse.toNat+m.val]!
def initial := [327684]
def second := List.replicate 4 327684
def supply (y : Row) := batch initial (batch [316512] (batch second y))
def n (m : Label) : Nat := [11,12,12,10][m.val]!
def a (m : Label) : Nat := [1443,1728,3715,536][m.val]!
def firstPlan (m : Label) := [(n m,if m=3 then "13333" else "31333")]
def widthAt (m : Label) : Nat := [23,21,23,21][m.val]!
def source (m : Label) := join 1 19 316512 (a m)
def shell (m : Label) : Nat := [1385700,754916,1844452,521444][m.val]!
def changed (m : Label) (pulse : Bool) := shell m + 2048*pulse.toNat
def outWidth (m : Label) : Nat := [14,12,13,9][m.val]!
def outPath := parse "133"
def finishPlan (m : Label) (pulse : Bool) : Steps := [
  [(10,"13333"),(10,"33331"),(11,"13333"),(14,"13333")],
  [(14,"13333"),(15,"33133"),(16,"13333"),(17,"31333")],
  [(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333")],
  [(9,"13333"),(11,"33331"),(10,"13333"),(12,"13333")],
  [(13,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(13,"31333"),(14,"31333"),(12,"13333"),(13,"33133")],
  [(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333")],
  [(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333")]][4*pulse.toNat+m.val]!

set_option maxRecDepth 5000
set_option maxHeartbeats 90000000

theorem guards : initial.all guard=true ∧ guard 316512=true ∧ second.all guard=true := by
  have s : guard 327684=true := by
    have h := Holly.safe 0
    change (guard 327684 && true)=true at h
    simpa using h
  simp [initial,second,s]
  decide +kernel

theorem firstRoute (m : Label) :
    check (n m) (a m) initial (firstPlan m) (width (packet m)) (data (packet m))=true := by
  decide +revert +kernel

theorem present (m : Label) :
    14≤widthAt m ∧ widthAt m≤23 ∧ (shell m).testBit 11=false ∧
    checkSteps (shell m) (widthAt m) (19+n m) (source m) (parse "33")=true := by
  decide +revert +kernel

theorem altered (m : Label) (pulse : Bool) (k : Fin 23) :
    (changed m pulse).testBit k.val=
      (if k.val=11 then pulse else (shell m).testBit k.val) := by decide +revert +kernel

theorem pairs (m : Label) (pulse : Bool) (t : Fin 7) (k : Fin 2) :
    (evolve (changed m pulse) t.val).testBit k.val=(evolve (shell m) t.val).testBit k.val := by
  decide +revert +kernel

theorem cross (m : Label) (pulse : Bool) :
    elapsed outPath=7 ∧
    checkSteps (evolve (changed m pulse) 7) (outWidth m) (widthAt m)
      (changed m pulse) outPath=true := by decide +revert +kernel

theorem finishRoute (m : Label) (pulse : Bool) :
    check (width (image m pulse)) (data (image m pulse)) second (finishPlan m pulse)
      (outWidth m) (evolve (changed m pulse) 7)=true := by decide +revert +kernel

end Rule30.ForwardLoom.B75.Quartet
