import Rule30.LampStopCarrier29RimQuarterBoard
import Rule30.LampStopCarrier29RimQuarterReceiver

/-! Two successive physical digits drive an assignment with a cutoff of three
or one. Both arithmetic outputs survive at their ports as later instructions run. -/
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

namespace Adjust.Quarter.Threshold
open Rearm (Machine West)
open Pair.Twist (Command)

def place (d : Bool) (a : List Command) (s : RingScan.Tape) :=
  mount d (installation d (Return.body a s))

def elapsed (d : Bool) (a : List Command) := base d+880+2839*a.length
def span (a : List Command) := 10959+3918*a.length

variable {x : Row} {n k : Nat} {d : Bool} {s : RingScan.Tape} {a : List Command}

theorem preserve (h : Machine x n k (place d a s)) :
    Edge x (n+9219) 11 (contact k) (detail (odd k)) ∧
    Report x (n+9717) d k ∧
    Machine (frame x (elapsed d a)) (n+span a) (Return.code (Return.tally (test d k) a)) s := by
  obtain ⟨f,g,e⟩ := attached (s:=installation d (Return.body a s)) h
  obtain ⟨v,y⟩ := receive (by omega) g e
  have r := Return.runBank (by omega) v y
  rw [←Ruler.add,show base d+248+(632+2839*a.length)=elapsed d a by unfold elapsed;omega,
    show n+9717+328+(914+3918*a.length)=n+span a by unfold span;omega] at r
  exact ⟨f,g,r⟩

def operation (d : Bool) (a : List Command) : Rearm.Select.Word where
  size := span a
  time := elapsed d a
  action k := Return.code (Return.tally (test d k) a)
  install := place d a
  run h := (preserve h).2.2

theorem next (d : Bool) (a : List Command) (k : Nat) :
    (operation d a).action (Return.code k)=Return.code (Return.tally (decide (0<k+d.toNat)) a) := by
  have e : test d (Return.code k)=decide (0<k+d.toNat) := by
    unfold Return.code test
    simp only [decide_eq_decide]
    omega
  change Return.code (Return.tally (test d (Return.code k)) a)=_
  rw [e]

end Adjust.Quarter.Threshold
end Rule30.LampStop.Carrier29.Rim
