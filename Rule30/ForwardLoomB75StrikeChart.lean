import Rule30.ForwardLoomB75MeterTrack
import Rule30.HiddenTileHollyNineDetector

namespace Rule30.ForwardLoom.B75.Strike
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

abbrev Slot := Meter.Slot
def packet (m : Slot) : Phase := [0,5,8,1,6,3,2][m.val]!
def image (m : Slot) (pulse : Bool) : Phase :=
  [6,2,5,1,3,7,4,0,0,0,6,0,6,6][7*pulse.toNat+m.val]!
def signal (m : Slot) (pulse : Bool) := image m pulse=0

def initial := [327684]
def second := List.replicate 5 327684
def supply (y : Row) := batch initial (batch [316331] (batch second y))
def n (m : Slot) : Nat := [10,11,12,10,12,11,12][m.val]!
def a (m : Slot) : Nat := [112,1443,3715,536,1728,352,515][m.val]!
def firstPlan (m : Slot) := [(n m,["33313","31333","31333","13333",
  "31333","13333","13333"][m.val]!)]
def widthAt (m : Slot) : Nat := [19,23,23,21,21,20,23][m.val]!
def source (m : Slot) := join 1 19 316331 (a m)
def shell (m : Slot) : Nat := [426239,1384703,1843455,520447,753919,131327,991487][m.val]!
def changed (m : Slot) (pulse : Bool) := shell m + 2048*pulse.toNat
def outWidth (m : Slot) (pulse : Bool) : Nat :=
  [10,14,13,11,12,10,12,9,14,13,11,12,11,12][7*pulse.toNat+m.val]!
def outPath (m : Slot) (pulse : Bool) :=
  parse (if m=0 ∧ pulse=false then "331" else "133")
def finishPlan (m : Slot) (pulse : Bool) : Steps := [
  [(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333")],
  [(13,"13333"),(14,"31333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(10,"13333"),(10,"33331"),(11,"13333"),(14,"13333"),(15,"13333")],
  [(11,"33313"),(12,"31333"),(11,"13333"),(12,"31333"),(13,"33133")],
  [(12,"31333"),(13,"33331"),(13,"33133"),(13,"13333"),(16,"13333")],
  [(11,"13333"),(14,"13333"),(15,"13333"),(14,"31333"),(15,"33133")],
  [(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331")],
  [(12,"33133"),(14,"31333"),(15,"33133"),(16,"13333"),(17,"31333")],
  [(14,"31333"),(14,"13333"),(15,"33133"),(16,"13333"),(17,"31333")],
  [(14,"13333"),(14,"13333"),(15,"33133"),(16,"13333"),(17,"31333")],
  [(13,"13333"),(14,"33133"),(11,"31333"),(11,"13333"),(12,"13333")],
  [(12,"13333"),(14,"31333"),(15,"33133"),(16,"13333"),(17,"31333")],
  [(12,"31333"),(11,"33133"),(14,"13333"),(15,"13333"),(14,"31333")],
  [(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333")]][7*pulse.toNat+m.val]!

set_option maxRecDepth 5000
set_option maxHeartbeats 90000000

theorem guards : initial.all guard=true ∧ guard 316331=true ∧ second.all guard=true := by
  have s : guard 327684=true := by
    have h := Holly.safe 0
    change (guard 327684 && true)=true at h
    simpa using h
  simp [initial,second,s]
  decide +kernel

theorem firstRoute (m : Slot) :
    check (n m) (a m) initial (firstPlan m) (width (packet m)) (data (packet m))=true := by
  decide +revert +kernel

theorem present (m : Slot) :
    14≤widthAt m ∧ widthAt m≤23 ∧ (shell m).testBit 11=false ∧
    checkSteps (shell m) (widthAt m) (19+n m) (source m) (parse "33")=true := by
  decide +revert +kernel

theorem altered (m : Slot) (pulse : Bool) (k : Fin 23) :
    (changed m pulse).testBit k.val=
      (if k.val=11 then pulse else (shell m).testBit k.val) := by decide +revert +kernel

theorem pairs (m : Slot) (pulse : Bool) (t : Fin 7) (k : Fin 2) :
    (evolve (changed m pulse) t.val).testBit k.val=(evolve (shell m) t.val).testBit k.val := by
  decide +revert +kernel

theorem cross (m : Slot) (pulse : Bool) :
    elapsed (outPath m pulse)=7 ∧
    checkSteps (evolve (changed m pulse) 7) (outWidth m pulse) (widthAt m)
      (changed m pulse) (outPath m pulse)=true := by decide +revert +kernel

theorem finishRoute (m : Slot) (pulse : Bool) :
    check (width (image m pulse)) (data (image m pulse)) second (finishPlan m pulse)
      (outWidth m pulse) (evolve (changed m pulse) 7)=true := by decide +revert +kernel

theorem marks (m : Slot) (pulse : Bool) :
    signal m pulse ↔ pulse=true ∧ Meter.good (524288*m.val) := by
  unfold signal Meter.good
  decide +revert +kernel

end Rule30.ForwardLoom.B75.Strike
