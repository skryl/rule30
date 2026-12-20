import Rule30.BobbinLogicReturnWingsProgram

/-! Five read sweeps release a payload of arbitrary length on one
of two incoming phase histories. Each packet leaves those histories
unchanged, so the unselected payload entirely disappears. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Choice
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def signal : Bool → Tape
  | false => [1,1,1,3,4]
  | true => [4,0,1,0,1]

def clear : Bool → Tape
  | false => [1,1,4,4,3,3,0,0,2,3,0,3,0,2,4,1,1,2,3,1,0,2,2,0,1,0,0]
  | true => [0,4,4,0,0,0,2,4,3,2,1,1,4,2,2,3,2,4,4,1,1,0,4,3,3,0,0]

def rest : Bool → Tape
  | false => [1,4,1,3,4,1,1,2,0,1,2,4,3,4,2,3,0,2,4,1,4,1,2,0,1,0,3,0]
  | true => [4,0,0,1,4,3,3,4,1,0,2,3,3,4,3,4,3,0,3,4,0,1,1,1,2,2,1,4]

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [3,3,1,1,1,1,0,0,1,0,0,0,0,1,0,0,0,0,3,3,1,1,1,4,3,3,3,1,1,1,1,0,1,2,1,1,1,0,0,0,3,3,0,3]
  | false, ⟨1,_⟩ => [3,3,1,1,1,1,0,1,3,3,1,1,1,0,4,0,3,3,3,1,0,0,1,1,1,1,2,1,0,0,0,1,1,1,0,0,0,3,3,0,0,0,0,3]
  | false, ⟨2,_⟩ => [3,3,1,1,1,1,0,1,3,3,1,0,4,0,0,3,1,1,3,3,1,1,0,0,0,1,2,0,0,3,3,4,0,0,4,3,3,3,1,0,0,0,0,3,3,0,3]
  | false, ⟨3,_⟩ => [3,3,1,1,1,1,0,1,1,3,3,1,0,1,1,0,1,1,3,3,0,0,1,0,0,0,2,2,2,0,0,0,3,0,0,1,0,0,0,0,3,3,0,3]
  | false, _ => [3,3,1,1,1,1,0,0,1,0,0,2,1,0,0,3,3,1,1,4,3,3,2,2,0,3,0,1,1,1,1,0,1,0,0,0,0,3,3,0,0,0,0,3]
  | true, ⟨0,_⟩ => [3,3,1,1,1,1,0,1,1,0,0,0,3,3,1,1,1,4,0,1,1,1,4,0,0,0,0,1,4,3,3,3,1,1,1,0,0,0,3,3,0,3]
  | true, ⟨1,_⟩ => [3,3,1,0,0,1,1,0,0,1,1,1,0,0,3,3,1,1,1,4,0,0,3,3,3,1,0,0,0,1,1,1,4,0,1,0,0,0,0,3,3,0,3]
  | true, ⟨2,_⟩ => [3,3,1,1,4,0,1,0,1,1,0,0,0,0,3,3,1,1,1,4,3,3,3,1,1,1,0,0,0,3,3,0,3]
  | true, ⟨3,_⟩ => [0,1,3,3,1,0,0,0,0,3,3,1,1,4,0,0,4,3,3,3,1,1,1,0,0,0,3,3,0,0,0,0,3]
  | true, _ => [3,3,1,1,1,1,0,1,1,0,0,0,3,3,1,4,0,0,0,4,0,0,1,4,3,3,3,1,1,1,0,0,0,3,3,0,3]

theorem letter (i b : Bool) (d : Digit) :
    Sends (signal b) (packet i d) (signal b) (if i=b then [d] else []) := by
  apply Reel.sound
  cases i <;> cases b <;> decide +revert +kernel

theorem deliver (i b : Bool) (w : Tape) :
    Sends (signal b) (w.flatMap (packet i)) (signal b) (if i=b then w else []) := by
  induction w with
  | nil => simpa using Sends.empty (signal b)
  | cons d w ih =>
    have e := (letter i b d).join ih
    by_cases h : i=b <;> simpa [h] using e

def select (f : Bool → Tape) :=
  (f false).flatMap (packet false) ++ (f true).flatMap (packet true)

theorem chosen (b : Bool) (f : Bool → Tape) :
    Sends (signal b) (select f) (signal b) (f b) := by
  have e := (deliver false b (f false)).join (deliver true b (f true))
  cases b <;> simpa [select] using e

def dispatch (f : Bool → State) :=
  select (fun b => Drift.convert (rest b) (clear b ++ [(f b).write]) (f b).ones)

theorem release (b : Bool) (f : Bool → State) :
    Sends (signal b ++ rest b) (dispatch f) (signal b ++ (clear b ++ [(f b).write]))
      (f b).ones :=
  (chosen b _).thenRun (Drift.realizes (rest b) (clear b ++ [(f b).write]) (f b).ones
    (by cases b <;> rfl))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Choice
