import Rule30.LampStopCarrier29RimReturnLaunch

/-! Repeated autonomous selection. An unbounded register of the form 2h+1 is
read as a low digit and a delayed quotient. The new command leaves a register in
exactly the same representation, while the old quotient still arrives on its ray. -/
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

namespace Return
open Rearm (Machine West preload carrier)
open Rearm.Select (basic join)
open Pair.Twist (Command)
open Pair.Twist.Sense (payload adjustment untilRelease)

def code (h : Nat) := 2*h+1
abbrev tally := Pair.Twist.Sense.result
def choose (a : List Command) (k : Nat) := tally (decide (k≠1)) a

def trailer (a : List Command) := join (adjustment a) (basic (.add true))
def body (a : List Command) (s : RingScan.Tape) :=
  payload a ((trailer a).install (preload (carrier 0 (29*a.length)) s))
def place (a : List Command) (s : RingScan.Tape) := transfer (body a s)

def elapsed (a : List Command) := 4893+2839*a.length
def span (a : List Command) := 6816+3918*a.length

variable {x : Row} {n k : Nat} {s : RingScan.Tape} {a : List Command} {b : Bool}

theorem runBank (l : 2≤n) (f : Pair.Signal x n 0 0 (some b)) (d : West x n=body a s) :
    Machine (frame x (632+2839*a.length)) (n+(914+3918*a.length)) (code (tally b a)) s := by
  have i := Pair.Twist.Sense.complete (s:=(trailer a).install
    (preload (carrier 0 (29*a.length)) s)) a l f d
  have h := (trailer a).run (s:=preload (carrier 0 (29*a.length)) s) i
  have z : (trailer a).size=1430*a.length+715 ∧ (trailer a).time=976*a.length+488 := by
    simp only [trailer,Rearm.Select.join,basic,Rearm.Op.span,Rearm.Op.ticks,
      (Pair.Twist.Sense.size a).1,(Pair.Twist.Sense.size a).2]
    exact ⟨trivial,trivial⟩
  have r : (trailer a).action (Pair.Twist.added b a)=a.length+code (tally b a) := by
    change (adjustment a).action (Pair.Twist.added b a)+1=_
    rw [Pair.Twist.Sense.action,Pair.Twist.Sense.equalizer]
    exact Nat.add_assoc _ _ _
  rw [z.1,z.2,r] at h
  have g := h.live
  rw [Nat.mul_add] at g
  have v := Rearm.common h.space g h.west
  rw [←Ruler.add,←Ruler.add,show untilRelease a+(976*a.length+488+29*a.length)=632+2839*a.length by
      unfold untilRelease;omega,show n+(199+2488*a.length)+(1430*a.length+715)=n+(914+3918*a.length)
        by omega] at v
  exact v

theorem deliver (h : Machine x n k (place a s)) :
    Machine (frame x (elapsed a)) (n+span a) (code (choose a k)) s := by
  obtain ⟨f,d⟩ := gate (s:=body a s) h
  have g := runBank (by omega) f d
  rw [←Ruler.add,show 4261+(632+2839*a.length)=elapsed a by unfold elapsed;omega,
    show n+5902+(914+3918*a.length)=n+span a by unfold span;omega] at g
  exact g

def operation (a : List Command) : Rearm.Select.Word where
  size := span a
  time := elapsed a
  action k := code (choose a k)
  install := place a
  run := deliver

def update (a : List Command) (k : Nat) := tally (decide (0<k)) a

theorem stepCode (a : List Command) (k : Nat) :
    (operation a).action (code k)=code (update a k) := by
  have e : decide (code k≠1)=decide (0<k) := by
    unfold code
    by_cases h : k=0
    · simp [h]
    rw [decide_eq_true (by omega : 2*k+1≠1),decide_eq_true (by omega : 0<k)]
  change code (tally (decide (code k≠1)) a)=_
  rw [e]
  rfl

theorem retained (h : Machine x n (code k) (place a s)) :
    Edge x (n+5410) 58 (3886+58*k) (burst true) ∧
    Machine (frame x (elapsed a)) (n+span a) (code (update a k)) s := by
  have f := front (s:=plate (body a s)) h
  have e : odd (code k)=true := by unfold odd code; exact decide_eq_true (by omega)
  rw [e,show code k/2=k by unfold code;omega] at f
  have d := (operation a).run (s:=s) h
  rw [stepCode] at d
  exact ⟨f,d⟩

end Return
end Rule30.LampStop.Carrier29.Rim
