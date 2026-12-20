import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadBoard

/-!
Two alternative routes take the same 28 ticks and twelve-ray stride
as a pair of commands. One realizes a single decrement, the other
clears the low register without changing the high register.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 7700
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 1024
set_option Elab.async false

def launch (d : Bool) := Register.pulses (if d then "33332013332320300" else "33311303133203")
def land (d : Bool) := Register.pulses (if d then "33330212030" else "33332330222030")
def interim (d : Bool) (r : Reg) : Reg := ⟨!r.lo,r.hi ^^ (d && r.lo)⟩
def result (d : Bool) (r : Reg) := if d then action dec r else ⟨false,r.hi⟩
def half (d : Bool) (v : Reg) : State :=
  if d then ((true,true,v.lo,v.lo),true,!v.lo,false,v.hi)
  else ((true,!v.lo,!v.lo,true),!v.lo,!v.lo,false,v.hi)
def middle (d : Bool) (r : Reg) : Panel :=
  let v := interim d r
  (low v.lo,half d v)
def remaining (u : Panel) (a b c d e f : Bool) : Panel :=
  let j := u.1.2
  let k := u.2.1
  let l := u.2.2
  (((j.2.2.1,j.2.2.2,k.1,k.2.1),k.2.2.1,k.2.2.2,l.1,l.2.1),
    (l.2.2.1,l.2.2.2,a,b),c,d,e,f)

theorem duration (v : Bool) : (launch v).length+(land v).length=28 := by cases v <;> rfl

theorem first : ∀v l h a b c d e f,
    (launch v).foldl march (pad ⟨l,h⟩ a b c d e f)=middle v ⟨l,h⟩ := by
  intro v l
  cases v <;> cases l <;> decide +kernel

theorem second : ∀v l h a b c d e f,
    (land v).foldl march (remaining (middle v ⟨l,h⟩) a b c d e f)=
      packed (result v ⟨l,h⟩) := by
  intro v l
  cases v <;> cases l <;> decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
