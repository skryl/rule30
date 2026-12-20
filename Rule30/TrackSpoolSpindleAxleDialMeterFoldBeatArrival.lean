import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatPort

/-!
Translate the release pin into the stationary receiver's coordinates.
The translation uses the known nominal time, independent of the sum.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Port
open Ruler (frame)
open Zero (Pending)
set_option maxHeartbeats 1300000
set_option maxRecDepth 5300

def onward (x y : Row) (j : Int) (T : Nat) (p : Int) : Row :=
  view (mount x (view y (p-(j-193))) j T) (j-193-p+↑(T+144:Nat))
def entry (x y : Row) (j : Int) (T : Nat) : Row := onward x y j T 7

variable {x : Row} {j : Int} {T n : Nat} {v : Bool}

theorem shifted (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) (p : Int) :
    let z := Rule30.run (onward x y j T p) (T+144)
    (∀i,i<p → z i=y i) ∧ z p=(decide (n=0) && !v) := by
  obtain ⟨g,w⟩ := release h a (view y (p-(j-193)))
  let u := mount x (view y (p-(j-193))) j T
  have q (i : Int) : Rule30.run (onward x y j T p) (T+144) i=
      frame u (T+144) (j-193-p+i) := by
    have d := congrFun (focus u (j-193-p+↑(T+144:Nat)) (T+144)) (i-↑(T+144:Nat))
    rw [show view (frame u (T+144)) (j-193-p+↑(T+144:Nat)) (i-↑(T+144:Nat))=
      frame u (T+144) (j-193-p+i) by rw [view,show j-193-p+↑(T+144:Nat)+(i-↑(T+144:Nat))=
        j-193-p+i by omega],frame,Int.sub_add_cancel] at d
    exact d
  dsimp only
  constructor
  · intro i l
    rw [q]
    exact (g _ (by omega)).trans (by rw [view,show p-(j-193)+(j-193-p+i)=i by omega])
  rw [q,Int.sub_add_cancel]
  exact w

theorem joined (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) :
    let z := Rule30.run (entry x y j T) (T+144)
    (∀i,i<7 → z i=y i) ∧ z 7=(decide (n=0) && !v) :=
  shifted h a y 7

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Port
