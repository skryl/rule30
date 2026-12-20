import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomPreamble

/-!
Place the infinite controller at a generated sign's release point.
No western preamble or periodic tail depends on the actual sign.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Carrier (ray)
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 6100
set_option maxHeartbeats 2300000

def Placed (x : Row) (s : Code) (b : Bool) := ∀i,i≤8 → x i=board s b i
def place (j : Int) (s : Code) := view (board s false) (8-(j-193))
def prewire (x : Row) (j : Int) (t : Nat) (s : Code) :=
  Port.mount x (place j s) j t
def release (x : Row) (j : Int) (t : Nat) (s : Code) :=
  view (prewire x j t s) (shift j (t+144))
def beam (x : Row) (T m : Nat) (s : Code) :=
  release (Guard.beam x T m Guard.sense) (site T m Guard.sense.length)
    (epoch T m Guard.sense.length) s

variable {x y : Row} {j : Int} {n t T L m : Nat} {v b : Bool} {s : Code}

theorem held (h : Placed (ray x n) s b) : Held x n 0 (loop s) b := by
  refine ⟨realize (fun i a=>(h i (by omega)).trans (if_pos a)),?_⟩
  rw [read8,read4,read4]
  repeat rw [h _ (by decide)]
  rfl

theorem inlet (l : ∀i,i<j-193 → frame y n i=place j s i)
    (d : frame y n (j-193)=b) :
    Placed (view (frame y n) (j-201)) s b := by
  intro i a
  by_cases e : i=8
  · subst i
    rw [view,show j-201+8=j-193 by omega,d,(independent s b).1]
  rw [view,l _ (by omega),place,view,show 8-(j-193)+(j-201+i)=i by omega,
    (independent s b).2 i e]

theorem fire (h : Pending x j (t+wait n v) true) (a : 12∣t) (s : Code) :
    Placed (ray (release x j t s) (t+144)) s (decide (n=0) && !v) := by
  obtain ⟨l,d⟩ := Port.release h a (place j s)
  have r : ray (release x j t s) (t+144)=view (frame (prewire x j t s) (t+144)) (j-201) := by
    funext i
    rw [ray,release,Guard.probe,view,shift,show j-201+2*↑(t+144:Nat)+(i-↑(t+144:Nat))-↑(t+144:Nat)=
      j-201+i by omega]
  rw [r]
  exact inlet l d

theorem activate (h : Bank.Boot x T L b) (l : 0<m) (s : Code) :
    Held (beam x T m s) (issue T m) 0 (loop s) (!b) := by
  obtain ⟨a,p⟩ := across h m Guard.sense (Guard.logic.1 _)
  have z := fire (Zero.pending p) a s
  rw [sign b l] at z
  exact held z

theorem keep (x : Row) (T m : Nat) (s : Code) :
    Agree (view (beam x T m s) (-(offset T m))) x 0 := by
  intro i l
  have f := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [view,beam,release,view,offset,issue,West.date,Int.add_neg_cancel_left,
    prewire,Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

theorem common (x y : Row) (T m : Nat) (s : Code) (i : Int)
    (h : i≤ -(2*(issue T m:Int))) : beam x T m s i=beam y T m s i := by
  have a : i+2*↑(epoch T m Guard.sense.length+144:Nat)≤0 := by unfold issue West.date at h;omega
  rw [beam,beam,release,release,view,view,prewire,prewire,
    Port.mount,Port.mount,Drive.board,Drive.board,
    if_pos (by unfold shift;omega),if_pos (by unfold shift;omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
