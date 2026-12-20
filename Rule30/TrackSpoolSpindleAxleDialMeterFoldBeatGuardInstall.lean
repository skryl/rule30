import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardLand
import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrowBoard

/-!
Only one timing unit per signed contribution is needed for this
connection. The entire signed tape and the later stationary program
operate in a single ordinary Rule 30 evolution.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Bank (Boot)
open Parity.Borrow (close)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800

def install (x y : Row) (T : Nat) (w : ListOf) :=
  entry (Meter.mount x T (cap (chain 1 w))) y (site T 1 w.length) (epoch T 1 w.length)
def offset (j : Int) (T : Nat) := edge j T-193-7+↑(date T)
def shift (T l : Nat) := offset (site T 1 l) (epoch T 1 l)
def moved (x y : Row) (T : Nat) (w : ListOf) :=
  view (install x y T w) (-(shift T w.length))

variable {x : Row} {T L : Nat} {w : ListOf} {b : Bool}

theorem landed (h : Boot x T L b) (d : 0≤count w b) (y : Row) :
    Contact.Landed (install x y T w) y (decide (count w b=0) && !Meter.value w b)
      (date (epoch T 1 w.length)) := by
  obtain ⟨a,u⟩ := across h 1 w d
  have z := land (Zero.pending u) a y
  rw [show decide (1*(count w b).toNat=0)=decide (count w b=0) by apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega] at z
  exact z

theorem closed (h : Boot x T L b) (d : 0≤count w b) (y : Row) :
    Contact.Landed (install x y T (close w)) y (decide (count w b=0))
      (date (epoch T 1 (close w).length)) := by
  have z := landed (w:=close w) h (by rw [(Parity.Borrow.closed w b).1];exact d) y
  rw [(Parity.Borrow.closed w b).1,(Parity.Borrow.closed w b).2,Bool.not_false,Bool.and_true] at z
  exact z

theorem east (x y : Row) (T : Nat) (w : ListOf) : Agree (moved x y T w) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  change lane (Meter.mount x T (cap (chain 1 w)))
    (receiver (edge (site T 1 w.length) (epoch T 1 w.length)) y)
    (site T 1 w.length) (epoch T 1 w.length) (shift T w.length+(-shift T w.length+i))=x i
  rw [Int.add_neg_cancel_left,lane,Port.mount,Drive.board,
    if_neg (by unfold west site;omega),line,if_neg (by unfold site;omega),
    Meter.mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
