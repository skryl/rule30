import Rule30.BobbinLogicReturnCyclerRelayBranch

/-! Packets release two independently chosen words. The intervening
register adapter protects one zero per stored unit on both branches. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [2,2,2,1,1,1,1,3,3,1,1,1,0,0,0,1,1,1,4,0,1,0,0,0,0,3,3,1,1,4,0,0,4,3,1,2,2]
  | false, ⟨1,_⟩ => [2,2,2,1,1,1,1,3,3,1,1,1,0,0,0,1,1,4,0,3,3,0,0,0,0,1,4,3,3,3,1,1,1,0,0,0,3,3,4,0,0,4,3,1,2,2]
  | false, ⟨2,_⟩ => [2,2,2,1,1,1,2,2,2,2,3,3,1,1,1,0,0,0,0,3,3,1,4,0,0,4,0,0,0,3,1,1,1,3,3,1,1,1,4,0,1,0,0,0,0,3,3,4,0,0,4,3,1,2,2]
  | false, ⟨3,_⟩ => [2,2,2,1,1,0,3,3,0,0,1,1,1,0,0,0,3,3,1,1,4,0,0,4,3,1,2,2]
  | false, _ => [2,2,2,1,1,1,2,2,2,2,3,3,1,1,1,0,0,0,0,3,3,1,1,1,4,0,0,4,2,3,1,2,2]
  | true, ⟨0,_⟩ => [2,2,2,1,1,1,2,2,2,2,3,3,1,1,1,0,1,1,0,0,0,0,3,3,1,1,1,0,0,0,4,3,3,4,3,1,1,1,0,0,0,0,3,3,0,0,0,4,3,1,2,2]
  | true, ⟨1,_⟩ => [2,2,2,1,1,1,2,2,2,2,3,3,1,1,0,1,2,1,1,1,1,0,0,0,0,1,0,0,0,0,3,3,1,1,1,4,0,0,4,3,1,2,2]
  | true, ⟨2,_⟩ => [2,2,2,1,3,3,1,1,1,0,0,0,1,1,3,3,1,3,3,3,1,1,0,0,0,0,1,0,0,0,0,3,3,1,1,4,0,0,4,3,1,2,2]
  | true, ⟨3,_⟩ => [2,2,2,1,1,1,2,2,2,2,3,3,1,1,1,0,0,0,0,3,3,1,1,1,4,0,0,4,0,0,1,0,0,0,3,1,2,2]
  | true, _ => [2,2,2,1,1,1,1,3,3,1,1,3,3,1,0,0,0,3,3,2,2,2,2,0,0,0,0,3,1,1,1,0,0,0,0,3,3,1,1,1,4,0,0,4,3,1,2,2]

theorem letter (i b : Bool) (d : Digit) :
    Sends (signal b) (packet i d) (signal b) (if i=b then [d] else []) := by
  apply Reel.sound
  cases b <;> cases i <;> decide +revert +kernel

theorem emit (i b : Bool) (w : Tape) :
    Sends (signal b) (w.flatMap (packet i)) (signal b) (if i=b then w else []) := by
  induction w with
  | nil => simpa using Sends.empty (signal b)
  | cons x xs ih =>
    have h := (letter i b x).join ih
    by_cases e : i=b <;> simpa [e] using h

def select (g : Bool → Tape) :=
  (g false).flatMap (packet false) ++ (g true).flatMap (packet true)

theorem emitBoth (b : Bool) (g : Bool → Tape) :
    Sends (signal b) (select g) (signal b) (g b) := by
  have h := (emit false b (g false)).join (emit true b (g true))
  cases b <;> simpa [select] using h

def lane (b : Bool) : Tape := if b then [2,1,1,4] else [0,2,1,4]
def left : Tape := [2,2,2,1,1,1,1,3,3,1,1,1,0,0,0,1,3,3,3,3]
def right : Tape := [3,1,1,1,1,0,0,3,3,0,0,3,1,2,2]
def hold (n : Nat) := left++Reel.ticks 0 n++right

theorem beginAt (b : Bool) : Sends (signal b) left (lane b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem endAt (b : Bool) : Sends (lane b) right (signal b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem both (b : Bool) (n : Nat) :
    Sends (signal b) (hold n) (signal b) (Reel.ticks 0 n) := by
  have e : Sends (lane b) [0] (lane b) [0] := by
    apply Reel.sound
    cases b <;> decide +kernel
  simpa only [hold,List.nil_append,List.append_nil] using
    ((beginAt b).join (Reel.copies e n)).join (endAt b)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
