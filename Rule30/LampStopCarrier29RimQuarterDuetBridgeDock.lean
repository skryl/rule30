import Rule30.LampStopCarrier29RimQuarterDuetBridgeProgram
import Rule30.LampStopCarrier29RimQuarterDuetSingle

/-! A finite sequence of sign-dependent loads followed by an intrinsic alarm.
The translated orbit has the previous working registers, every generated
decision and one fixed physical detector. The placement and alarm date
depend only on lengths. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Chain
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

def cut (w : List Bool) (p : Program) := index (copies 16 w) (script p)
def contact (w : List Bool) (p : Program) :=
  Sensor.dateAt (copies 16 w) (script p) (mode true p) 0
def shiftTo (w : List Bool) (p : Program) :=
  Sensor.position (cut w p) (contact w p)
def raw (w : List Bool) (p : Program) :=
  Sensor.native (copies 16 w) (script p) false (mode true p) 0
def board (w : List Bool) (p : Program) :=
  Sensor.placed (copies 16 w) (script p) false (mode true p) 0
def onset (w : List Bool) (u : Program) :=
  Fan.base (copies 16 w)+time true u
def origin (w : List Bool) (u : Program) :=
  Carrier29.port (copies 16 w)+size u
def decision (w : List Bool) (p : Program) := eval p (w.count true)

variable (w : List Bool) (p : Program)

theorem clock : contact w p=onset w p+moment (mode true p) 0 := rfl
theorem location : cut w p=origin w p+9717 := rfl

theorem transported (t : Nat) (i : Int) :
    run (board w p) t (i+↑t-shiftTo w p)=frame (raw w p) t i :=
  Sensor.same _ _ _ _ _ _ _

theorem result :
    Output.value (copies 16 w) (script p)=code (mode true p) (decision w p) := by
  change runOn true p (List.count true (copies 16 w))=_
  rw [Rim.tally]
  exact acts _ _ _

def closer (d : Bool) (T : Nat) := mount d (Sensor.install false d 0 (Sensor.endTape T))

theorem armed :
    Rearm.Machine (frame (raw w p) (Fan.base (copies 16 w)))
      (Carrier29.port (copies 16 w)) (code true (w.count true))
      (install true p (closer (mode true p) (contact w p))) := by
  have a := Rearm.arm_read (copies 16 w) (install true p (closer (mode true p) (contact w p)))
  rw [Rim.tally] at a
  exact a

theorem stages (u v : Program) (a : Bank) :
    let x := raw w (u++a::v)
    let d := mode true u
    let n := cut w u
    let r := decision w u
    Cue (frame x (onset w u+base d)) n r (!d) true (Sensor.state false) ∧
    run (board w (u++a::v)) (contact w u)
      (↑(contact w u)-↑(n+10:Nat)-shiftTo w (u++a::v))=decide (0<r) ∧
    Rearm.Machine (frame x (onset w (u++[a]))) (origin w (u++[a]))
      (code false (Return.update a r))
      (install false v (closer false (contact w (u++a::v)))) := by
  dsimp only
  have h := visit (u:=u) (a:=a) (v:=v) (armed w (u++a::v))
  dsimp only at h
  rw [←Ruler.add (raw w (u++a::v)) (Fan.base (copies 16 w)) (time true u),
    ←Ruler.add,←Ruler.add,←Ruler.add,lastMode,mode] at h
  refine ⟨h.1,?_,?_⟩
  · rw [show (↑(contact w u):Int)-↑(cut w u+10:Nat)-shiftTo w (u++a::v)=
        -↑(cut w u+10:Nat)+↑(contact w u)-shiftTo w (u++a::v) by omega,
      transported]
    exact h.2.1
  rw [onset,origin,duration,distance,time,time,size,size,Nat.add_zero,Nat.add_zero,
    ←Nat.add_assoc,←Nat.add_assoc]
  exact h.2.2

theorem finalCount :
    Cue (frame (raw w p) (onset w p+base (mode true p)))
      (cut w p) (decision w p) (!(mode true p)) true (Sensor.state false) := by
  obtain ⟨l,e,b,_⟩ := coding (mode true p) (decision w p)
  have u := Sensor.still (copies 16 w) (script p) false (mode true p) 0
    (decision w p) (by rw [result];exact l)
  rw [result,e,b] at u
  exact u

theorem alarm (t : Nat) :
    detector.fires (run (board w p) t) ↔
      t=Dock.date (contact w p) ∧ decision w p=0 := by
  rw [board,Sensor.alarm _ _ _ _ _ (by omega) (by intro h;contradiction),
    result,Sensor.active,(coding _ _).2.2.2]
  simp [Sensor.answer,contact]

theorem left :
    let t := contact w p
    HiddenTile.Restart.Past (board w p) (Landing.limit t t) :=
  (Sensor.landing (copies 16 w) (script p) false (mode true p) 0
    (by omega) (by intro h;contradiction)).past

theorem right (i : Int) (h : 19≤i+shiftTo w p) :
    board w p i=Carrier29.east 0 (i+shiftTo w p+1).toNat :=
  Sensor.beyond _ _ _ _ _ _ h

theorem independent (v : List Bool) (h : w.length=v.length) (i : Int)
    (l : i+shiftTo w p≤ -↑(Carrier29.port (copies 16 w))) :
    board w p i=board v p i :=
  Sensor.independent _ _ _ _ _ _ (by rw [Rim.width,Rim.width,h]) _ l

end Chain
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
