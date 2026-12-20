import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadRepeat

/-! Let the actual eight-phase source supply the high operand of a two-bit controller. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000

structure Load where
  pulses : Stream
  lo : Bool

def place (j : Int) (s : Load) := view (plant s.pulses ⟨s.lo,false⟩) (16-(j-193))
def center (j : Int) (n : Nat) := j-209+2*↑n
def prewire (x : Row) (j : Int) (t : Nat) (s : Load) :=
  Port.mount x (place j s) j t
def release (x : Row) (j : Int) (t : Nat) (s : Load) :=
  view (prewire x j t s) (center j (t+144))
def beam (x : Row) (T m : Nat) (s : Load) :=
  release (Guard.beam x T m Guard.sense) (site T m Guard.sense.length)
    (epoch T m Guard.sense.length) s
def offset (T m : Nat) := center (site T m Guard.sense.length) (issue T m)

variable {x y : Row} {j : Int} {n t T L m : Nat} {v b : Bool} {s : Load}

theorem inlet (l : ∀i,i<j-193 → frame y n i=place j s i)
    (d : frame y n (j-193)=b) :
    Placed (view (frame y n) (j-209)) s.pulses ⟨s.lo,b⟩ := by
  intro i a
  by_cases e : i=16
  · subst i
    rw [view,show j-209+16=j-193 by omega,d]
    rfl
  rw [view,l _ (by omega),place,view,show 16-(j-193)+(j-209+i)=i by omega]
  simp only [plant,e,if_false]

theorem fire (h : Pending x j (t+wait n v) true) (a : 12∣t) (s : Load) :
    Placed (ray (release x j t s) (t+144)) s.pulses ⟨s.lo,decide (n=0) && !v⟩ := by
  obtain ⟨l,d⟩ := Port.release h a (place j s)
  have r : ray (release x j t s) (t+144)=view (frame (prewire x j t s) (t+144)) (j-209) := by
    funext i
    rw [ray,release,Guard.probe,view,center,show j-209+2*↑(t+144:Nat)+(i-↑(t+144:Nat))-↑(t+144:Nat)=
      j-209+i by omega]
  rw [r]
  exact inlet l d

theorem activate (h : Bank.Boot x T L b) (l : 0<m) (s : Load) :
    Slot (beam x T m s) (issue T m) 0 s.pulses ⟨s.lo,!b⟩ := by
  obtain ⟨a,p⟩ := across h m Guard.sense (Guard.logic.1 _)
  have z := fire (Zero.pending p) a s
  rw [sign b l] at z
  exact setup z

theorem keep (x : Row) (T m : Nat) (s : Load) :
    Agree (view (beam x T m s) (-(offset T m))) x 0 := by
  intro i l
  have f := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [view,beam,release,view,offset,issue,West.date,Int.add_neg_cancel_left,
    prewire,Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

theorem common (x y : Row) (T m : Nat) (s : Load) (i : Int)
    (h : i≤ -(2*(issue T m:Int))) : beam x T m s i=beam y T m s i := by
  have a : i+2*↑(epoch T m Guard.sense.length+144:Nat)≤0 := by unfold issue West.date at h;omega
  rw [beam,beam,release,release,view,view,prewire,prewire,
    Port.mount,Port.mount,Drive.board,Drive.board,
    if_pos (by unfold center;omega),if_pos (by unfold center;omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
