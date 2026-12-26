import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortStream
import Rule30.LampStopQuintWireAlarm

/-! Attach a stationary all-ticks detector to a finite list of jobs.
Its western background is fixed across all inputs and all programs. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 7200
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

open LampStop.Quint
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)

namespace Station

def date (w : List Bool) (n : Nat) := ready w+Wire.Alarm.time n
def anchor (w : List Bool) (n : Nat) := Wire.Alarm.origin (date w n) n
def tape (w : List Bool) (v : List Wire.Job) :=
  Wire.deck (Receiver.endcap (date w v.length) false) (anchor w v.length) v
def row (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :=
  host w j p q (anchor w v.length) (tape w v)
def changed (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :=
  opposite w j p q (anchor w v.length) (tape w v)

theorem installed (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :
    Fits (run (row w j p q v) (ready w)) (anchor w v.length)
      (Wire.Alarm.load (date w v.length) v (bit w j p q)) :=
  launch w j p q _ _

theorem wiring (w : List Bool) (j : Nat) (p q : Bool)
    (u v : List Wire.Job) (a : Wire.Job) :
    let x := row w j p q (u++a::v)
    let i := anchor w (u++a::v).length-208*↑u.length
    let b := Wire.eval u (bit w j p q)
    run x (ready w+522*u.length) (i-4)=b ∧
    run x (ready w+(522*u.length+42)) (i-30)=(b ^^ a.operand) := by
  dsimp only
  rw [run_add,run_add (row w j p q _)]
  exact Wire.command (z:=Receiver.endcap (date w (u++a::v).length) false)
    (installed w j p q (u++a::v))

private theorem dock {x : Row} {v : List Wire.Job} {d k m : Nat} {b : Bool}
    (h : Fits (run x m) (Wire.Alarm.origin d v.length) (Wire.Alarm.load d v b))
    (l : k+m+Wire.Alarm.time v.length=d) (t : Nat) :
    detector.fires (run x t) ↔ t+k=Dock.date d ∧ Wire.eval v b=true := by
  rw [Wire.Alarm.load] at h
  have r := Wire.final h
  rw [show Wire.Alarm.origin d v.length-208*↑v.length=Dock.port d+8 by unfold Wire.Alarm.origin;omega] at r
  have z := Receiver.release r
  have e : d-k=m+(522*v.length+7) := by unfold Wire.Alarm.time at l;omega
  rw [←run_add,←run_add,←e] at z
  rw [Sentry.reached (k:=k) (d:=d) (by omega) z.1,z.2]
  cases Wire.eval v b <;> simp [branch] <;> decide

theorem alarm (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) (t : Nat) :
    detector.fires (run (row w j p q v) t) ↔
      t=Dock.date (date w v.length) ∧ Wire.eval v (bit w j p q)=true :=
  dock (k:=0) (d:=date w v.length) (m:=ready w) (b:=bit w j p q) (v:=v)
    (installed w j p q v) (by unfold date;omega) t

theorem noTimer (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :
    detector.eventually (row w j p q v) ↔ Wire.eval v (bit w j p q)=true :=
  ⟨fun ⟨t,h⟩ => ((alarm w j p q v t).mp h).2,fun h => ⟨_,(alarm w j p q v _).mpr ⟨rfl,h⟩⟩⟩

theorem inverted (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) (t : Nat) :
    detector.fires (run (changed w j p q v) t) ↔
      t+event w=Dock.date (date w v.length) ∧ Wire.eval v (!bit w j p q)=true :=
  dock (k:=event w) (d:=date w v.length) (m:=90) (b:=!bit w j p q) (v:=v)
    (redirected w j p q (anchor w v.length) (tape w v)) rfl t

theorem west (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :
    Past (row w j p q v) (Wire.Alarm.cutoff (date w v.length) v.length-4*↑(ready w)) := by
  apply Borrow.Landing.backwards
  have h := installed w j p q v
  have b := Receiver.bounded (date w v.length)
  have e := Wire.west (Receiver.finite (date w v.length) false) (anchor w v.length) v
    (by unfold anchor Wire.Alarm.origin;omega)
  intro i l
  unfold Wire.Alarm.cutoff at l
  rw [h i (by unfold anchor Wire.Alarm.origin;omega),
    Wire.Alarm.load,Wire.field,Quint.face,if_pos (by unfold Wire.Alarm.origin;omega)]
  exact e _ l

end Station

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
