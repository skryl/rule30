import Rule30.BobbinLogicReturnCallsCell

/-! Six sweeps carry a bit past a stored high without modifying it.
A controller in the gap can print either of two arbitrary programs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

def pulse (b : Bool) : Tape :=
  if b then [1,1,1,1,1,1] else [0,0,1,1,1,1]
def arrive (b : Bool) : Tape :=
  if b then [1,1,1,1,1,1] else [0,1,1,1,1,1]
def depart (b : Bool) : Tape :=
  if b then [2,1,1,1,1,1] else [1,0,1,1,1,1]

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [0,3,1,3,3,1,4,3,1,4,4,3,4,0,0,1,1,0,0,0,1,2,1,1,4,3,0,3,3,1,1,1,1,0,0,3,1,4,0,3,0,0,0]
  | false, ⟨1,_⟩ => [0,0,4,4,0,0,0,1,1,1,1,2,1,1,0,0,1,1,1,2,1,1,4,3,0,0,0,0,3,3,1,1,1,0,0,3,3,1,0,0,0]
  | false, ⟨2,_⟩ => [0,0,0,1,1,1,4,3,4,3,3,3,3,1,1,1,0,0,4,0,0,0,1,0,0,3,3,2,2,0,4,3,3,3,0,0]
  | false, ⟨3,_⟩ => [0,2,0,0,0,4,1,0,0,0,0,1,2,4,1,1,1,4,0,0,2,2,2,0,0,3,2,0,0,3,3,0,0,3,4,0,3,0,0,0]
  | false, _ => [3,3,3,4,1,1,0,1,4,3,1,4,1,1,4,3,1,0,1,1,1,1,4,4,2,0,0,3,0,0,0,3,3,0,0,3,4,0,3,0,0,0]
  | true, ⟨0,_⟩ => [0,0,1,1,1,1,4,0,1,1,1,0,0,0,1,0,0,1,0,2,1,4,1,4,0,0,3,3,2,0,0,0,3,3,0,3,1,1,4,0]
  | true, ⟨1,_⟩ => [1,1,1,0,0,0,0,4,1,2,2,2,2,0,0,0,2,2,1,1,4,4,2,0,0,0,3,3,2,0,0,3,3,1,4,3,1,1,4,0]
  | true, ⟨2,_⟩ => [0,2,2,2,0,0,0,0,4,1,1,2,1,1,1,4,0,0,0,4,0,0,3,2,0,3,3,1,0,0,3,3,1,0,0,0]
  | true, ⟨3,_⟩ => [0,2,0,0,0,4,1,0,0,0,1,1,4,1,1,4,0,3,2,0,0,0,0,3,3,0,0,3,4,0,3,0,0,0]
  | true, _ => [0,0,3,1,3,3,1,1,3,4,1,1,1,4,3,4,4,0,2,0,0,3,0,0,0,3,3,1,0,0,3,3,1,0,0,0]

def bridge : Tape := [1,1,1,1,3,3,4,2,0,3,3,1,2,0,2,2,2,2,1,1,1,1,2,2,2,0,0,4,3,1,1,1,0,0,0,1,0]

theorem align (b : Bool) : Sends (pulse b) bridge (arrive b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem restore (b : Bool) : Sends (depart b) [3,3,3,3] (pulse b) [] := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem letter (a b : Bool) (i : Digit) :
    Sends (pulse b) (packet a i) (pulse b) (if a=b then [i] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem half (a b : Bool) (u : Tape) :
    Sends (pulse b) (u.flatMap (packet a)) (pulse b) (if a=b then u else []) := by
  by_cases h : a=b
  · rw [if_pos h]
    have g (i : Digit) : Sends (pulse b) (packet a i) (pulse b) [i] := by
      simpa [h] using letter a b i
    simpa using Race.encode (u:=fun i => [i]) g u
  rw [if_neg h]
  exact Race.erased (fun i => by simpa [h] using letter a b i) u

def pair (f : Bool → Tape) :=
  (f false).flatMap (packet false) ++ (f true).flatMap (packet true)

theorem choose (b : Bool) (f : Bool → Tape) :
    Sends (pulse b) (pair f) (pulse b) (f b) := by
  have h := (half false b (f false)).join (half true b (f true))
  cases b <;> simpa [pair] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
