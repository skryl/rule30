import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualEnd
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardTrial

/-!
A common contact for the eastward five-site register and the fixed
stationary controller. Every sampled moving strip translates to the
same physical orbit used by the stationary controller.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open Guard (length nominal Quiet)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1400000
set_option maxRecDepth 4100

def date (T : Nat) := nominal T+146
def offset (j : Int) (T : Nat) := Guard.edge j T-197-7+↑(date T)
def row (x y : Row) (j : Int) (T : Nat) := lane x (receiver (Guard.edge j T) y) j T
def entry (x y : Row) (j : Int) (T : Nat) := view (row x y j T) (offset j T)
def interior (x y : Row) (j : Int) (T : Nat) := frame (row x y j T) (nominal T)

variable {x y : Row} {j : Int} {n T t : Nat} {v : Bool}

theorem before (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) (l : t<date T) :
    Quiet (frame (row x y j T) t) (pos (Guard.edge j T) (nominal T) t) := by
  by_cases u : t+92≤nominal T
  · exact early h a _ u
  by_cases w : t<nominal T
  · have d : 96≤nominal T := by unfold nominal length;omega
    have g := approach h a (receiver (Guard.edge j T) y) (k:=t-(nominal T-96)) (by omega)
    rw [show nominal T-96+(t-(nominal T-96))=t by omega,
        show Guard.edge j T+2-↑(t-(nominal T-96):Nat)=pos (Guard.edge j T) (nominal T) t by
          unfold pos;omega] at g
    exact g
  obtain ⟨p,q⟩ := launched (Guard.continued h a) (by unfold nominal;omega)
    (target (Guard.edge j T) (receiver (Guard.edge j T) y))
  have g := closing (j:=Guard.edge j T) p q (k:=t-nominal T) (by unfold date at l;omega)
  rw [←Ruler.add,show nominal T+(t-nominal T)=t by omega,
      show Guard.edge j T-94-↑(t-nominal T:Nat)=pos (Guard.edge j T) (nominal T) t by
        unfold pos;omega] at g
  exact g

theorem silent (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) (l : t<date T) :
    ¬Probe.detector.fires (Rule30.run (entry x y j T) t) := by
  intro f
  apply before h a y l
  intro i r
  have z := (Probe.fires _).mp f ⟨i,r⟩
  dsimp only at z
  rw [entry,Guard.probe,show offset j T+(-36+↑i)-↑t=pos (Guard.edge j T) (nominal T) t+↑i by
    unfold offset pos date;omega] at z
  exact z.symm

theorem sample (x y : Row) (j : Int) (T t : Nat) (i : Int) :
    Rule30.run (entry x y j T) (nominal T+t) i=
      frame (interior x y j T) t (Guard.edge j T-197+(i+139-↑t)) := by
  rw [entry,Guard.probe,Ruler.add,interior,
    show offset j T+i-↑(nominal T+t:Nat)=Guard.edge j T-197+(i+139-↑t) by
      unfold offset date;omega]

theorem fiveSites {q : Nat}
    (h : Has (frame (interior x y j T) (144+t)) (Guard.edge j T-197) 5 q) :
    Has (Rule30.run (entry x y j T) (nominal T+144+t)) (5+↑t) 5 q := by
  intro i l
  rw [Nat.add_assoc,sample,
    show (5:Int)+↑t+↑i+139-↑(144+t:Nat)=↑i by omega]
  exact h i l

theorem land (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) :
    Ready (interior x y j T) (Guard.edge j T) n v ∧
    Has (Rule30.run (entry x y j T) (nominal T+144)) 5 5 (five (answer n v)) ∧
    Contact.Landed (entry x y j T) y (answer n v) (date T) := by
  obtain ⟨u,g,w,d⟩ := release (Guard.continued h a) (by unfold nominal;omega)
    (receiver (Guard.edge j T) y)
  refine ⟨u,?_,fun _ l=>silent h a y l,?_,?_⟩
  · have q := fiveSites (x:=x) (y:=y) (T:=T) (j:=j) (t:=0) g
    simpa only [Nat.add_zero,Int.natCast_zero,Int.add_zero] using q
  · intro i l
    rw [date,sample]
    exact (w _ (by unfold Guard.edge; omega)).trans (by
      rw [receiver,view]
      rw [show 7-(Guard.edge j T-197)+(Guard.edge j T-197+(i+139-↑(146:Nat)))=i by omega])
  rw [date,sample,show Guard.edge j T-197+(7+139-↑(146:Nat))=Guard.edge j T-197 by omega]
  exact d

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
