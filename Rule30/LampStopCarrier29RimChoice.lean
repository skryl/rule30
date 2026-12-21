import Rule30.LampStopCarrier29RimSigned
import Rule30.LampStopCarrier29RimRecover

/-! The sign actually chooses the next fresh bank. A single edit on its generated
pin changes the later stationary first marker to the alternate branch's output. -/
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Output.Route
open Rearm.Select (join basic)
open Pair.Twist (Command)
open Pair.Twist.Sense (bank setup address ticks)
abbrev countIf := Pair.Twist.Sense.result

def chooseBank (u : Script) (a : List Command) (v : Script) :=
  join u (join (bank a) v)

def editTime (w : List Bool) (u : Script) := time w u+68
def editRay (w : List Bool) (u : Script) := cut w u+97
def pin (w : List Bool) (u : Script) (a : List Command) (v : Script) :=
  site (cut w (chooseBank u a v)) (time w (chooseBank u a v)) (editTime w u) (editRay w u)
def test (w : List Bool) (u : Script) (a : List Command) (v : Script) :=
  altered (run (row w (chooseBank u a v)) (editTime w u)) (pin w u a v) (!(selected w u))

theorem schedule (w : List Bool) (u : Script) (a : List Command) (v : Script) :
    time w (chooseBank u a v)=time w u+ticks a+v.time ∧
    cut w (chooseBank u a v)=cut w u+address a+v.size := by
  simp only [time,cut,chooseBank,Rearm.Select.join,bank,Nat.add_assoc]
  exact ⟨trivial,trivial⟩

theorem available (w : List Bool) (u : Script) (a : List Command) (v : Script) :
    Rearm.Machine (frame (program w (chooseBank u a v)) (time w u))
      (cut w u) (value w u) (setup a (v.install tail)) := by
  rw [time,Ruler.add]
  exact u.run (Rearm.arm_read _ _)

theorem pinValue (w : List Bool) (u : Script) (a : List Command) (v : Script) :
    run (row w (chooseBank u a v)) (editTime w u) (pin w u a v)=selected w u := by
  have q := (Pair.Twist.Sense.Touch.diverted a (available w u a v)).1
  rw [row,pin,reading,editTime,Ruler.add]
  exact q

theorem opposite {w : List Bool} {u : Script} {a : List Command} {v : Script}
    {k : Nat} {b : Bool}
    (h : v.action (2*countIf (!(selected w u)) a)=70*k+b.toNat) :
    First (test w u a v)
      (deadline (time w (chooseBank u a v)) k-editTime w u) (b ^^ odd k) := by
  have q := (Pair.Twist.Sense.Touch.diverted a (available w u a v)).2
  have o := v.run (s:=tail) q
  obtain ⟨r,s⟩ := schedule w u a v
  apply replay (x:=program w (chooseBank u a v)) (s:=editRay w u)
    (by rw [r];unfold editTime ticks;omega) (by unfold editRay;omega)
  rw [r,s,editTime,editRay,
      show time w u+ticks a+v.time-(time w u+68)=ticks a-68+v.time by unfold ticks;omega,
      Ruler.add _ (time w u)]
  rw [←Ruler.add] at o
  rw [←h]
  exact o

theorem replaced (w : List Bool) (u : Script) (a : List Command) (b : Bool) :
    First (test w u (inflate a) (basic (.add b)))
      (deadline (time w (bundle u a b)) (countIf (!(selected w u)) a)-editTime w u)
      (b ^^ odd (countIf (!(selected w u)) a)) := by
  apply opposite
  change 2*countIf (!(selected w u)) (inflate a)+b.toNat=_
  unfold countIf
  rw [weight]
  omega

def check := basic (.reset false)
def anyHigh (s : Bool) (a : List Command) := decide (0<countIf s a)

theorem tested (w : List Bool) (u : Script) (a : List Command) :
    First (row w (chooseBank u a check)) (deadline (time w (chooseBank u a check)) 0)
      (anyHigh (selected w u) a) := by
  apply timed
  change (false ^^ decide (0<2*countIf (selected w u) a)).toNat=_
  simp [anyHigh]

theorem retested (w : List Bool) (u : Script) (a : List Command) :
    First (test w u a check) (deadline (time w (chooseBank u a check)) 0-editTime w u)
      (anyHigh (!(selected w u)) a) := by
  rw [←Bool.xor_false (anyHigh _ _)]
  apply opposite (k:=0)
  change (false ^^ decide (0<2*countIf (!(selected w u)) a)).toNat=_
  simp [anyHigh]

end Output.Route
end Rule30.LampStop.Carrier29.Rim
