import Rule30.BobbinLogicReel
import Rule30.BobbinLogicReturnCutBoolean

/-! A regenerated instruction held through any number of identical
pulses. The two encodings have exactly the same entrance and exit
phases, while only one of them writes a new register unit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
open Action (act rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def sourcePhase : Tape := [0,0,2,0,3,0]
def targetPhase : Tape := [4,1,2,3,3,2]
def localPhase (b : Bool) := if b then [0,2,4,0,2,4] else sourcePhase
def guardL (b : Bool) : Tape := if b then [2,1,1,4,0,4,0,2,3,4,0,2,4,3,3,0,4,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,0,0,0,1,2,4,1,2,4,1,2,4,1,2,2,3,0,1,2,3,1,2,3,4,0,4,0,2,2,4,4,0,2,3,1,3,4,3,2,2,3,3,4,0,0,1,3,0,1,0,1,1,2,1,1,1,3,1,3,4,1,3,1,3,4,1,3,4,1,3,1,1,2,4,3,4,3,4,0,4,4,1,1,3,4,3,2,2,3,3,0,1,0,1,3,0,4,1,1,1,3,4,1,3,2,3,2,1,2,2,1,1,2,1,2,3,3,0,1] else []
def guardR (b : Bool) : Tape := if b then [2,3,3,4,3,0,1,0,1,3,3,0,1,2,1,1,2,3,1,1,3,2,2,4,3,3,0,3,0,4,0,2,1,2,1,2,3,2,2,1,2,3,2,2,1,2,3,2,2,3,4,3,0,1,2,3,1,3,4,3,3,4,3,1,3,2,3,3,2,3,3,4,1,1,3,1,3,2,3,2,4,3,0,4,0,0,1,2,1,2,0,2,3,4,3,2,3,4,4,0,3,3,0,1,1,2,2,3,3,4,4,0,3,4,0,4,2,4,2,4,3,4,4,2,4,3,4,4,3,4,2,2,4,2,4,4,3,4,4,0,1,1,2,1,3,3,0,1,0,0,1,1,3,4,4,0,4,0,2,3,2,3,4,3,4,0,4,3,4,0,2,3,4,0] else [3,4,3,4,1,3,4,1,3,4,2]
def data (b : Bool) (n : Nat) := guardL b++Reel.ticks 0 n++guardR b
def count (b : Bool) (k n : Nat) := n+if b then k else 0

theorem prefixStep (b : Bool) :
    Sends sourcePhase (guardL b) (localPhase b) (guardL b++Reel.ticks 0 b.toNat) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem suffixStep (b : Bool) :
    Sends (localPhase b) (guardR b) targetPhase (guardR b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem cell (b : Bool) :
    Sends (localPhase b) [0] (localPhase b) [0] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem execute (b : Bool) (n : Nat) :
    Sends sourcePhase (data b n) targetPhase (data b (b.toNat+n)) := by
  have h := ((prefixStep b).join (Reel.copies (cell b) n)).join (suffixStep b)
  simpa only [data,Reel.ticks_add,List.append_assoc] using h

theorem run (b : Bool) (k n : Nat) :
    Sends (rep sourcePhase k) (data b n) (rep targetPhase k) (data b (count b k n)) := by
  induction k with
  | zero =>
    rw [show count b 0 n=n by simp [count]]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e := ih.thenRun (execute b (count b k n))
    rw [show b.toNat+count b k n=count b (k+1) n by cases b <;> simp [count] <;> omega] at e
    rw [Action.rep.back,Action.rep.back]
    exact e

theorem cost (b : Bool) (n : Nat) :
    (data b n).length=n+if b then 325 else 11 := by
  rw [data,List.length_append,List.length_append,Reel.ticks_size]
  cases b
  · change 0+n+11=n+11
    omega
  · change 151+n+174=n+325
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
