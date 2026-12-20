import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPoll

/-!
A signed tape supplies the actual duration. The gate is already
running while the tape is scanned. The first data-dependent visit
is fixed by the nominal tape length, so its site can be specified
before either computation starts.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Zero (Pending)
open LampStop.Borrow.Toggle
open HiddenTile.Restart (Past)
open Parity.Borrow (close)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5300

def port (T l : Nat) := site T 128 l
def start (T l : Nat) := epoch T 128 l
def polls (T l : Nat) := leadTime (start T l)
def mounted (z : Row) (T : Nat) (u : ListOf) := Meter.mount z T (cap (chain 128 u))
def coupled (z w : Row) (e : Int) (T : Nat) (u : ListOf) (x y : Bool) :=
  fit (mounted z T u) w (port T u.length) e (start T u.length) x y
def copy (z : Row) (T l : Nat) := home z (port T l) (start T l)
def readPin (z : Row) (k : Nat) := Rule30.run z (tick 1 k) (siteAt k+4)

structure Link (s z w : Row) (e : Int) (T : Nat) (u : ListOf) (b x y : Bool) : Prop where
  keeps : Agree (copy s T u.length) z 0
  ends : ∀v,w=Contact.program v → Past s (-415-1152*↑v.length) ∧
    Pulse.Blank s (endAt e (port T u.length) (start T u.length))
  run : Control s w 1 (polls T u.length+(count u b).toNat) (Meter.value u b) x y (result x y)
  pin : readPin s (polls T u.length)=((!x) ^^ (decide (count u b=0) && !Meter.value u b))

variable {z : Row} {T n L : Nat} {e : Int} {u : ListOf} {x y b : Bool}

theorem left (T l : Nat) : port T l<0 := by
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  unfold port site
  omega

theorem clear (h : Pulse.Blank z e) (l : 0≤e) (T : Nat) (u : ListOf) :
    Pulse.Blank (mounted z T u) e := by
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  intro i a
  rw [mounted,Meter.mount,if_neg (by omega),h _ a]

theorem linked (h : Pulse.Blank z e) (l : 0≤e) (p : Bank.Boot z T L b)
    (d : 0≤count u b) (w : Row) (x y : Bool) :
    Link (coupled z w e T u x y) z w e T u b x y := by
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  have r := left T u.length
  have m : port T u.length≤e := by omega
  have q := clear h l T u
  obtain ⟨a,t⟩ := across p 128 u d
  have f := Zero.pending t
  refine ⟨?_,?_,control q m f a w x y,?_⟩
  · intro i a'
    rw [copy,coupled,preserve q m _ _ _ _ _ (by omega),mounted,Meter.mount,if_neg (by omega)]
  · intro v c
    subst w
    exact tails m _ _ v _ _
  have r := pinAt q m f a w x y
  rw [show decide ((count u b).toNat=0)=decide (count u b=0) by
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega] at r
  exact r

theorem closed {s w : Row} (h : Link s z w e T (close u) b x y) :
    Control s w 1 (polls T (close u).length+(count u b).toNat) false x y (result x y) ∧
    readPin s (polls T (close u).length)=((!x) ^^ decide (count u b=0)) := by
  have r := h.run
  have p := h.pin
  rw [(Parity.Borrow.closed u b).1,(Parity.Borrow.closed u b).2] at r p
  exact ⟨r,by simpa only [Bool.not_false,Bool.and_true] using p⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
