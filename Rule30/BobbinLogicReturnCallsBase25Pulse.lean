import Rule30.BobbinLogicReturnCallsBase25Switch

/-! Use the same pair of neutral six-sweep signals twice. Four
adapters put the signals into the middle of the two controllers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def pulse (b : Bool) : Tape := if b then [4,0,1,0,1,1] else [1,0,3,0,1,0]

def inlet (later b : Bool) : Tape :=
  if later then if b then [3,0,3,4,1,3] else [0,3,1,1,2,0]
  else if b then [3,3,4,4,1,2] else [0,2,4,0,1,4]

def outlet (later b : Bool) : Tape :=
  if later then if b then [0,3,4,1,3,1] else [2,0,4,1,3,0]
  else if b then [0,4,4,1,0,0] else [2,4,0,1,4,4]

def left (later : Bool) : Tape :=
  if later then [0,3,1,2,2,4,1,3,3,1,1,0,0,0,3,3,2,4,1,1,1,1,0,0,3] else [1,4,0,2,0,3,1,1]

def right (later : Bool) : Tape :=
  if later then [3,3,1,3,3,1,4,0,0,3,1,2,0,3,2,2,2,0] else [1,0,0,3,3,1,1,0,2,1,1,0,0,0,0,3,3,4,3,3,2,2]

theorem neutral (b : Bool) : Sends (pulse b) [2] (pulse b) [2] := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem receive (s b : Bool) : Sends (inlet s b) (left s) (pulse b) [] := by
  apply Reel.sound
  cases s <;> cases b <;> decide +kernel

theorem leave (s b : Bool) : Sends (pulse b) (right s) (outlet s b) [] := by
  apply Reel.sound
  cases s <;> cases b <;> decide +kernel

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [1,1,1,0,1,1,1,0,3,3,1,0,3,3,4,3,1,1,3,4,1,4,3,3,3,1,1,0,0,3]
  | false, ⟨1,_⟩ => [1,0,3,3,1,2,0,3,3,1,1,4,3,3,3,0,0,3,3,1,1,1,1,0,0,0,0,3]
  | false, ⟨2,_⟩ => [1,0,0,3,3,4,0,3,3,1,4,0,0,3,3,3,4,1,0,0,3,2,0,3,1,1,1,0,0,0,0,3]
  | false, ⟨3,_⟩ => [3,3,1,0,2,1,1,1,1,0,0,1,2,0,0,3,2,0,0,0,3,1,0,1,1,1,1,0,0,3]
  | false, _ => [3,3,1,3,3,1,4,3,1,1,1,2,2,2,2,1,2,1,1,4,3,3,0,0,3,3,1,1,0,0,0,0,3]
  | true, ⟨0,_⟩ => [3,3,1,0,1,2,1,3,4,3,4,3,1,3,3,4,0,0,3,2,4,0,1,1,0,3,1,1,0,0,0,1,1,1,0,0,3]
  | true, ⟨1,_⟩ => [1,1,1,1,2,0,3,3,0,0,1,0,0,0,0,3,3,1,1,1,0,0,0,0,3]
  | true, ⟨2,_⟩ => [3,3,1,0,1,1,1,1,0,0,1,0,0,3,0,2,0,0,0,3,1,1,1,0,1,1,1,1,0,0,3]
  | true, ⟨3,_⟩ => [3,3,1,0,0,3,3,4,3,1,4,1,1,1,1,2,2,4,3,4,4,3,3,3,1,1,1,1,0,0,3]
  | true, _ => [1,0,0,3,3,4,0,1,0,1,0,3,3,3,4,1,1,1,2,3,1,3,0,3,3,2,4,1,1,1,1,0,0,3]

theorem letter (a b : Bool) (i : Digit) :
    Sends (pulse b) (packet a i) (pulse b) (if a=b then [i] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem select (a b : Bool) (u : Tape) :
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
  have g := (select false b (f false)).join (select true b (f true))
  cases b <;> simpa [pair] using g

/-- False for the middle control, true for the final control. -/
def wire (last : Bool) (a b : Tape) := if last then b else a

def source (last s b : Bool) := wire last (inlet s b) (pulse b)
def sink (last s b : Bool) := wire last (pulse b) (outlet s b)

def step (last s : Bool) (f : Bool → Tape) :=
  if last then pair f ++ right s else left s ++ pair f

theorem route (last s b : Bool) (f : Bool → Tape) :
    Sends (source last s b) (step last s f) (sink last s b) (f b) := by
  cases last
  · exact (receive s b).join (choose b f)
  have h := (choose b f).join (leave s b)
  rw [List.append_nil] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
