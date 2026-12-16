import Rule30.ForwardLoomParcelCheck

/-! The first write, the optional write, and the register boundary
are taken from one uninterrupted trajectory. A second route begins
on a copied row with just site three reversed. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle
open Watched.Control (Rail build)

def rest (w : Word) := Recall.pre (align (Harvest.orientation w)) (Harvest.rail w)
def arrival (b : Bool) (w : Word) := Recall.line (branch b) (rest w) ahead
def saved (b flip : Bool) (w : Word) := build (rest w) (selected b flip)
def release (b flip : Bool) (w : Word) := register b flip (Harvest.orientation w)
def edited (b : Bool) (w : Word) := Recall.reverseAt (run (Parcel.input b w) 76) 2

theorem frontRoute (b : Bool) (w : Word) :
    Route (Parcel.input b w) 21 (arrival b w) := by
  rw [Parcel.input,Harvest.lane,Parcel.script,transfer,write,Cycle.combine,Cycle.combine,
    Cycle.combine]
  exact Harvest.route safeFront frontRhythm rfl _

theorem branchRoute (b : Bool) (w : Word) :
    Route (arrival b w) 17 (saved b false w) :=
  Harvest.route (safeBranch b) (branchRhythm b) rfl _

theorem writeRoute (b : Bool) (w : Word) :
    Route (Parcel.input b w) 38 (saved b false w) :=
  (frontRoute b w).join (branchRoute b w)

theorem change (b : Bool) (w : Word) : Parcel.edited b w=saved b true w := by
  rw [Parcel.edited,show 76=2*38 from rfl,(writeRoute b w).eq,saved,Recall.change];rfl

theorem alignRoute (b flip : Bool) (w : Word) :
    Route (saved b flip w) 43 (Harvest.scan w (release b flip w)) :=
  Harvest.route (safeAlign b flip _) (alignRhythm _) (sizeAlign _) _

theorem released (b flip : Bool) (w : Word) :
    low (home ((b ^^ flip) ^^ Harvest.orientation w)) (release b flip w) :=
  reaches _ _ _

theorem through (b : Bool) (w : Word) :
    Route (Parcel.input b w) 81 (Harvest.scan w (release b false w)) :=
  (writeRoute b w).join (alignRoute b false w)

theorem altered (b : Bool) (w : Word) :
    Route (Parcel.edited b w) 43 (Harvest.scan w (release b true w)) := by
  rw [change]
  exact alignRoute _ _ _
end Rule30.ForwardLoom.Parcel
