import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardExterior

/-!
Arbitrary positive stretch factors keep the same Boolean contract.
The source interpretation is unchanged after translating the whole
board to put the stationary controller at its designated site.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Bank (Boot)
open Parity.Borrow (close)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

def bias (T l m : Nat) := offset (site T m l) (epoch T m l)
def home (z : Row) (T l m : Nat) := view z (-(bias T l m))
def test (w : ListOf) (b : Bool) := decide (count w b=0) && !Meter.value w b

variable {x : Row} {T L m : Nat} {w : ListOf} {b : Bool}

theorem reached (h : Boot x T L b) (d : 0≤count w b) (y : Row) (l : 0<m) :
    Contact.Landed (scaled x y T w m) y (test w b) (date (epoch T m w.length)) := by
  obtain ⟨a,u⟩ := across h m w d
  have z := land (Zero.pending u) a y
  have r : decide (m*(count w b).toNat=0)=decide (count w b=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  rw [r] at z
  exact z

theorem testClose (w : ListOf) (b : Bool) : test (close w) b=decide (count w b=0) := by
  rw [test,(Parity.Borrow.closed w b).1,(Parity.Borrow.closed w b).2,Bool.not_false,Bool.and_true]

theorem earlier (x y : Row) (T : Nat) (w : ListOf) (m : Nat) :
    Agree (home (scaled x y T w m) T w.length m) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  change lane (Meter.mount x T (cap (chain m w)))
    (receiver (edge (site T m w.length) (epoch T m w.length)) y)
    (site T m w.length) (epoch T m w.length) (bias T w.length m+(-bias T w.length m+i))=x i
  rw [Int.add_neg_cancel_left,lane,Port.mount,Drive.board,
    if_neg (by unfold west site;omega),line,if_neg (by unfold site;omega),
    Meter.mount,if_neg (by omega)]

theorem blank {y : Row} {i : Int} (g : Pulse.Blank x i)
    (u : 0≤i) : Pulse.Blank (scaled x y T w m) (i-bias T w.length m) := by
  intro j l
  have e := earlier x y T w m (j+bias T w.length m) (by omega)
  rw [home,view,show -(bias T w.length m)+(j+bias T w.length m)=j by omega] at e
  exact e.trans (g _ (by omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
