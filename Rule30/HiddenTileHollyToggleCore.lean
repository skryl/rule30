import Rule30.HiddenTileHollyTack

/-! A reversible eight-state path with a single exposed Boolean admission.
The split falls eleven ticks into the eleventh command. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle
open Ivy.Bud (check)
open Two.Feedback.Control.Dense (Steps)
open Rule30.Packet (evolve)
open Plan.Packed (join)
open Stride (elapsed checkSteps parse)

def first : List Nat := List.replicate 10 327684
def second : List Nat := 280555::List.replicate 6 327684
def gate (y : Row) := batch first (batch [338699] (batch second y))

def native (i : Value) : Bool := [false,true,true,true,false,true,false,false][i.val]!
def target (i : Value) (v : Bool) : Value := [5,0,5,0,3,2,1,7,6,4,6,4,1,7,3,2][2*i.val+v.toNat]!
def startWidth (i : Value) : Nat := [18,23,20,21,16,23,13,22][i.val]!
def startWord (i : Value) : Nat := [119136,91840,106968,769176,33283,2567811,1560,3913123][i.val]!
def span (i : Value) : Nat := [22,23,25,25,21,27,18,27][i.val]!
def shell (i : Value) : Nat := [1304864,2830112,31319248,18243184,1288320,65789056,201328,9654400][i.val]!
def scan (i : Value) : String := ["33113","33311","11333","31331","11333","33113","13331","11333"][i.val]!
private def spinIn (i : Value) : Steps := [
  [(11,"33331"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331")],
  [(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331")],
  [(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313")],
  [(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331"),(21,"33313")],
  [(12,"33133"),(11,"33331"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331")],
  [(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331"),(21,"33313"),(23,"31333")],
  [(10,"31333"),(12,"33133"),(11,"33331"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331")],
  [(11,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331")]][i.val]!
private def spinOut (i : Value) (v : Bool) : Steps := [
  [(19,"13333"),(21,"33133"),(23,"33133"),(21,"33331"),(23,"33331"),(23,"33331"),(21,"33313")],
  [(19,"13333"),(19,"33331"),(17,"33331"),(19,"33331"),(19,"33313"),(17,"33313"),(19,"13333")],
  [(21,"33313"),(22,"31333"),(22,"33331"),(24,"33133"),(22,"33331"),(23,"33331"),(21,"33313")],
  [(22,"31333"),(20,"33331"),(22,"33313"),(22,"33331"),(21,"33331"),(19,"33331"),(19,"33331")],
  [(22,"33313"),(24,"33331"),(24,"33133"),(24,"31333"),(24,"31333"),(24,"13333"),(24,"33331")],
  [(22,"33331"),(24,"33313"),(24,"13333"),(24,"33331"),(23,"33331"),(24,"33331"),(24,"33331")],
  [(23,"31333"),(22,"33331"),(22,"33331"),(23,"13333"),(23,"13333"),(22,"33313"),(19,"33331")],
  [(22,"33331"),(24,"33133"),(24,"13333"),(24,"33331"),(24,"33313"),(24,"33313"),(24,"33331")],
  [(17,"33331"),(13,"33331"),(14,"33331"),(15,"33331"),(16,"13333"),(17,"33331"),(19,"33313")],
  [(16,"33331"),(14,"33331"),(14,"33331"),(14,"33331"),(12,"33331"),(13,"33331"),(13,"33331")],
  [(24,"33313"),(24,"33313"),(22,"33313"),(24,"33331"),(24,"33331"),(24,"33331"),(24,"33331")],
  [(24,"13333"),(22,"33331"),(22,"33331"),(24,"33331"),(24,"33331"),(24,"33313"),(24,"33331")],
  [(16,"33313"),(16,"13333"),(16,"33331"),(14,"31333"),(15,"33331"),(15,"13333"),(14,"33331")],
  [(15,"33331"),(12,"33313"),(11,"33331"),(10,"31333"),(12,"33133"),(11,"33331"),(11,"33133")],
  [(24,"33313"),(23,"33331"),(24,"33313"),(24,"33331"),(24,"33331"),(22,"33331"),(23,"33331")],
  [(22,"33331"),(22,"33331"),(21,"33331"),(23,"13333"),(23,"31333"),(24,"33313"),(23,"33331")]][2*i.val+v.toNat]!

def raw (i : Value) := join 1 19 338699 (startWord i)
def inserted (i : Value) (v : Bool) :=
  shell i ^^^ (if v=native i then 0 else 2^10)

set_option maxRecDepth 6000
set_option maxHeartbeats 100000000

theorem guards : first.all guard=true ∧ guard 338699=true ∧ second.all guard=true := by
  have a : guard 327684=true := by
    have h := Holly.safe 0
    change (guard 327684 && true)=true at h
    simpa using h
  simp [first,second,a]
  decide +kernel

theorem firstPath (i : Value) :
    check (startWidth i) (startWord i) first (spinIn i)
      (width (entry i)) (data (entry i))=true := by decide +revert +kernel

theorem toContact (i : Value) :
    elapsed (parse (scan i))=11 ∧
    checkSteps (shell i) (span i) (19+startWidth i) (raw i) (parse (scan i))=true := by
  decide +revert +kernel

theorem exposes (i : Value) :
    10<span i ∧ span i≤27 ∧ (shell i).testBit 10=native i := by decide +revert +kernel

theorem bits (i : Value) (v : Bool) (k : Fin 27) :
    (inserted i v).testBit k.val=(if k.val=10 then v else (shell i).testBit k.val) := by
  decide +revert +kernel

theorem secondPath (i : Value) (v : Bool) :
    check (width (entry (target i v))) (data (entry (target i v))) second (spinOut i v)
      (span i-4) (evolve (inserted i v) 2)=true := by decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Toggle
