import Rule30.HiddenFollowPhaseScriptRun

/-!
All opcodes occupy the same number of cells and consume the same
number of ticks, independently of incoming data. Hold uses 52
ordinary register cycles. Both write opcodes replace the intervening
103 commands by 62 zero commands, 7 one commands, and 255 shorter
identity sections. The last three commands select the new value.
-/
namespace Rule30.HiddenFollow.Phase.Script
open Ruler (frame)
open Tap (value start out delay)

inductive Op where
  | hold
  | write (b : Bool)
  deriving DecidableEq

def Op.apply (a : Op) (d : Bool) : Bool := match a with
  | .hold => d
  | .write b => b

def times : Nat → List Symbol → List Symbol
  | 0,_ => []
  | n+1,v => v++times n v

def slot : Op → List Symbol
  | .hold => List.replicate 103 one
  | .write b => List.replicate 56 zero++List.replicate 255 .rest++
      times 5 [one,zero]++[one,.bit b,.bit (!b)]

set_option maxRecDepth 22000
set_option maxHeartbeats 30000000

theorem balanced (a : Op) (d : Bool) :
    width (slot a)=122982 ∧ shift (slot a)%34=13 ∧
    value (dest (out d) (slot a))=a.apply d ∧
    delay d+(duration (out d) (slot a)+(start (dest (out d) (slot a))+1))=92352 := by
  cases a with
  | hold => cases d <;> decide +kernel
  | write b => cases b <;> cases d <;> decide +kernel

theorem Live.slot {x : Row} {j : Int} {d : Bool} {a : Op} {v : List Symbol}
    (h : Live x j d (Script.slot a++one::v)) :
    Live (frame x 92352) (j-124176) (a.apply d) v := by
  obtain ⟨w,_,u,t⟩ := balanced a d
  have g := h.read
  rw [w,u,t,show j-↑(122982:Nat)-1194=j-124176 by omega] at g
  exact g

end Rule30.HiddenFollow.Phase.Script
