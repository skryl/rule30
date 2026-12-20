import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoop

/-! Deliver the actual signed deadline directly to the first flag cell. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
open Carrier (ray)
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 6000
set_option maxHeartbeats 2300000

def place (j : Int) (s : Code) := view (compact s) (8-(j-193))
def shift (j : Int) (n : Nat) := j-201+2*↑n
def prewire (x : Row) (j : Int) (t : Nat) (s : Code) :=
  Port.mount x (place j s) j t
def release (x : Row) (j : Int) (t : Nat) (s : Code) :=
  view (prewire x j t s) (shift j (t+144))
def beam (x : Row) (T m : Nat) (s : Code) :=
  release (Guard.beam x T m Guard.sense) (site T m Guard.sense.length)
    (epoch T m Guard.sense.length) s
def offset (T m : Nat) := shift (site T m Guard.sense.length) (issue T m)

variable {x y : Row} {j : Int} {n t T L m : Nat} {v b : Bool} {s : Code}

theorem inlet (l : ∀i,i<j-193 → frame y n i=place j s i)
    (d : frame y n (j-193)=b) :
    Joint (view (frame y n) (j-201)) (wire s) (entry false b) := by
  let z := view (frame y n) (j-201)
  have f (i : Int) (m : i<8) : z i=compact s i := by
    rw [show z i=frame y n (j-201+i) from rfl,l _ (by omega),place,view,
      show 8-(j-193)+(j-201+i)=i by omega]
  refine ⟨⟨fun i a=>(f _ (by omega)).trans (if_pos a),
    (f _ (by decide)).trans rfl,(f _ (by decide)).trans rfl,
    (f _ (by decide)).trans rfl,(f _ (by decide)).trans rfl⟩,
    (f _ (by decide)).trans rfl,(f _ (by decide)).trans rfl,(f _ (by decide)).trans rfl,?_⟩
  rw [view,show j-201+8=j-193 by omega,d];rfl

theorem fire (h : Pending x j (t+wait n v) true) (a : 12∣t) (s : Code) :
    Slot (release x j t s) (t+144) (wire s) (entry false (decide (n=0) && !v)) := by
  obtain ⟨l,d⟩ := Port.release h a (place j s)
  have r : ray (release x j t s) (t+144)=view (frame (prewire x j t s) (t+144)) (j-201) := by
    funext i
    rw [ray,release,Guard.probe,view,shift,show j-201+2*↑(t+144:Nat)+(i-↑(t+144:Nat))-↑(t+144:Nat)=
      j-201+i by omega]
  rw [Slot,r]
  exact inlet l d

theorem activate (h : Bank.Boot x T L b) (l : 0<m) (s : Code) :
    3∣issue T m ∧ Slot (beam x T m s) (issue T m) (wire s) (entry false (!b)) := by
  obtain ⟨a,p⟩ := across h m Guard.sense (Guard.logic.1 _)
  have z := fire (Zero.pending p) a s
  rw [sign b l] at z
  exact ⟨by unfold issue West.date;omega,z⟩

theorem keep (x : Row) (T m : Nat) (s : Code) :
    Agree (view (beam x T m s) (-(offset T m))) x 0 := by
  intro i l
  have f := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [view,beam,release,view,offset,issue,West.date,Int.add_neg_cancel_left,
    prewire,Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
