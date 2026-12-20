import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardEnd
import Rule30.LampStopBorrowToggleContactRun

/-!
A stationary controller starts from the zero test of a live q2 input.
Its prehistory is silent for all nonnegative delays. The command
tape, nominal date and output location are independent of the answer.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Zero (Pending)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1400000
set_option maxRecDepth 3800

def entry (x y : Row) (j : Int) (T : Nat) :=
  Port.entry (line x j (length T)) (Contact.launch y) (edge j T) (nominal T)

variable {x : Row} {j : Int} {n T t : Nat} {v : Bool}

theorem before (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) (l : t<date T) :
    Quiet (frame (lane x (receiver (edge j T) y) j T) t)
      (pos (edge j T) (nominal T) t) := by
  by_cases u : t+92≤nominal T
  · exact early h a _ u
  by_cases w : t<nominal T
  · have d : 96≤nominal T := by unfold nominal length;omega
    have g := approach h a (receiver (edge j T) y) (k:=t-(nominal T-96)) (by omega)
    rw [show nominal T-96+(t-(nominal T-96))=t by omega,
        show edge j T+4-↑(t-(nominal T-96):Nat)=pos (edge j T) (nominal T) t by unfold pos;omega] at g
    exact g
  obtain ⟨p,q⟩ := launched (continued h a) (by unfold nominal;omega)
    (Port.target (edge j T) (receiver (edge j T) y))
  have g := closing (j:=edge j T) p q (k:=t-nominal T) (by unfold date at l;omega)
  rw [←Ruler.add,show nominal T+(t-nominal T)=t by omega,
      show edge j T-92-↑(t-nominal T:Nat)=pos (edge j T) (nominal T) t by unfold pos;omega] at g
  exact g

theorem silent (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) (l : t<date T) :
    ¬ Probe.detector.fires (Rule30.run (entry x y j T) t) := by
  intro f
  apply before h a y l
  intro i r
  let z := lane x (receiver (edge j T) y) j T
  let offset := edge j T-193-7+↑(date T)
  have p := congrFun (focus z offset t) (-36+↑i-↑t)
  change frame (view z offset) t (-36+↑i-↑t) = frame z t (offset+(-36+↑i-↑t)) at p
  rw [show offset+(-36+↑i-↑t)=pos (edge j T) (nominal T) t+↑i by
    unfold offset pos date;omega,frame,Int.sub_add_cancel] at p
  exact ((Probe.fires _).mp f ⟨i,r⟩).symm.trans p

theorem land (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) :
    Contact.Landed (entry x y j T) y (decide (n=0) && !v) (date T) := by
  obtain ⟨p,q⟩ := Port.joined (continued h a) (by unfold nominal;omega) (Contact.launch y)
  exact ⟨fun _ l=>silent h a y l,p,q⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
