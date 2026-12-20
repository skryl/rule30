import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkFlag
import Rule30.LampStopBorrowToggleContactForkRun
import Rule30.LampStopBorrowToggleContactPeriod

/-!
One ordinary row, with the same five literal cells controlling both
an autonomous moving signed counter and a stationary Boolean program.
They share the input. The western source is the bit written at age 8.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open Rule30.LampStop.Borrow.Toggle
open Rule30.LampStop.Borrow.Toggle.Contact.Fork (rim)
set_option maxRecDepth 7200
set_option maxHeartbeats 3500000

def link (y : Row) (k : Nat) (B G H D L : Bool) :=
  Contact.Fork.mount (shift (rim k) B G H D L) y k

variable (y : Row) (k : Nat) (B G H D L : Bool)

theorem same (i : Int) (l : rim k≤i) :
    link y k B G H D L i=shift (rim k) B G H D L i :=
  Contact.Fork.same _ _ _ _ (by unfold rim date at *;omega)

theorem free_link (b g h d l : Bool) (i : Int) (p : i<rim k+2 ∨ rim k+6<i) :
    link y k B G H D L i=link y k b g h d l i := by
  unfold link Contact.Fork.mount
  simp only [free_inputs (rim k) B G H D L b g h d l i p]

theorem east (i : Int) (l : rim k+199≤i) :
    link y k B G H D L i=fixed (i-rim k+2) :=
  (same _ _ _ _ _ _ _ _ (by omega)).trans ((tails _ _ _ _ _ _).2 _ l)

theorem moving (j : Nat) :
    Fits (sample (link y k B G H D L) (rim k) j) (exec (init B G H D L) j) :=
  controller _ _ _ _ _ (same y k B G H D L) _

theorem written :
    Rule30.run (link y k B G H D L) 8 (rim k)=(!(gate B G H D L)) := by
  rw [link,Contact.Fork.visible _ _ _ _ _ (by unfold rim date;omega)]
  exact (circuit B G H D L (seed _ _ _ _ _ _) (bits _ _ _ _ _ _)).1

theorem branches (j : Nat) (u : j≤k) :
    Rule30.run (link y k B G H D L) (date j) (rim k-6-2*↑j)=rotate (gate B G H D L) j := by
  rw [link,Contact.Fork.visible _ _ _ _ _ (by unfold rim date;omega)]
  exact ((circuit B G H D L (seed _ _ _ _ _ _) (bits _ _ _ _ _ _)).2 j).1

theorem landed :
    Contact.Landed (link y k B G H D L) y (rotate (gate B G H D L) k) (date k) :=
  Contact.Fork.land (k:=k) (seed _ _ _ _ _ _) (load _ _ _ _ _ _) _

theorem stationary (g : Write.Script) (t : Nat) :
    Probe.detector.fires (Rule30.run (link (Contact.script g) k B G H D L) t) ↔
    ∃n,t=date k+97+288*n+96 ∧ g n=.read ∧
      Write.state g (rotate (gate B G H D L) k) n=true :=
  (landed _ _ _ _ _ _ _).infinite t

theorem bounded (w : List Write.Op) :
    HiddenTile.Restart.Past (link (Contact.program w) k B G H D L)
      (-411-1152*↑w.length-4*↑(date k)) :=
  Contact.Fork.fixedWest _ _ _

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
