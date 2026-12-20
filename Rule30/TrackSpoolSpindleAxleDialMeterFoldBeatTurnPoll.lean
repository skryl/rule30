import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnAttach

/-!
Install an eastern timing source on the full physical row.
Every occupied source ray is preserved. The ordinary two-bit
gate starts before the timing source begins its computation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open LampStop.Borrow.Toggle
open HiddenTile.Restart (Past)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200

def shift (j : Int) (T : Nat) := edge j (align T)-201
def core (z : Row) (j : Int) (T : Nat) := view (extend z j (align T)) (shift j T)
def endAt (e j : Int) (T : Nat) := e-shift j T
def fit (z w : Row) (j e : Int) (T : Nat) (x y : Bool) :=
  attach (core z j T) w (endAt e j T) x y
def home (u : Row) (j : Int) (T : Nat) := view (frame u 1) (-(shift j T))

variable {z : Row} {e j : Int} {n T : Nat} {v : Bool}

theorem bound (q : j≤e) (T : Nat) : 201≤endAt e j T := by unfold endAt shift edge;omega

theorem blank (h : Pulse.Blank z e) (q : j≤e) (T : Nat) :
    Pulse.Blank (core z j T) (endAt e j T) := by
  intro i l
  unfold endAt at l
  rw [core,view,extend,if_neg (by omega),h _ (by omega)]

theorem sync (h : Pending z j (T+wait (128*n) v) true) (a : 12∣T) :
    Pending (core z j T) 201 (charge (leadTime T+n) v) true := by
  have d := ready h a
  constructor
  · intro k u i l
    rw [core,focus,view,show shift j T+(201-24+↑i)=edge j (align T)-24+↑i by
      unfold shift;omega]
    exact d.1 k u i l
  intro i l
  rw [core,focus,view,show shift j T+(201+↑i)=edge j (align T)+↑i by unfold shift;omega]
  exact d.2 i l

theorem preserve (h : Pulse.Blank z e) (q : j≤e) (T : Nat) (w : Row) (x y : Bool) :
    Agree (home (fit z w j e T x y) j T) z j := by
  have d := agree (blank h q T) (bound q T) w x y
  intro i l
  have g : 201≤-(shift j T)+i := by unfold shift edge;omega
  rw [home,view,fit,d _ (by omega),dress,if_neg (by omega),
    core,view,Int.add_neg_cancel_left,extend,if_neg (by omega)]

theorem control (h : Pulse.Blank z e) (q : j≤e)
    (p : Pending z j (T+wait (128*n) v) true) (a : 12∣T) (w : Row) (x y : Bool) :
    Control (fit z w j e T x y) w 1 (leadTime T+n) v x y (result x y) :=
  active (blank h q T) (bound q T) w x y (sync p a)

theorem tails (q : j≤e) (T : Nat) (z : Row) (w : List Write.Op) (x y : Bool) :
    let u := fit z (Contact.program w) j e T x y
    Past u (-415-1152*↑w.length) ∧ Pulse.Blank u (endAt e j T) := by
  refine ⟨exterior _ _ _ _,?_⟩
  intro i l
  have b := bound q T
  rw [fit,attach,load,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),rolled,prime,if_neg (by omega)]

theorem pinAt (h : Pulse.Blank z e) (q : j≤e)
    (p : Pending z j (T+wait (128*n) v) true) (a : 12∣T) (w : Row) (x y : Bool) :
    let k := leadTime T
    Rule30.run (fit z w j e T x y) (tick 1 k) (siteAt k+4) =
      ((!x) ^^ (decide (n=0) && !v)) := by
  have g := ((control h q p a w x y).read (k:=leadTime T) (by omega)).2.2
  rw [signal,Guard.Stride.output,show decide (leadTime T=leadTime T+n)=decide (n=0) by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega] at g
  exact g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
