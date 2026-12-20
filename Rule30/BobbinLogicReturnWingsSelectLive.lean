import Rule30.BobbinLogicReturnWingsCarry

/-! Two arbitrary continuations for the read with a live population.
The short prefix aligns the two exit histories with the emitters.
All packets for the inactive continuation vanish on this same run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def align : Tape := [0,0,1,0,0,0,0,3,3,1,4,0,0,0,0,3,1,1,1,3,3,1,0,0,1,1,1]

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [1,1,0,0,3,3,1,1,1,4,0,0,0,0,3,1,1,3,3,1,0,0,0,0,3,3,4,3,3,1,2,2,2,2,0,0,0,0,3,0,1,1,1,1,0,0,0,1,0,0,1,1,1]
  | false, ⟨1,_⟩ => [1,1,0,0,3,3,1,1,1,4,0,0,0,0,3,1,1,3,3,1,0,0,0,0,3,3,1,1,1,4,3,3,1,2,2,2,2,0,3,0,1,1,1,1,0,0,0,1,0,0,1,1,1]
  | false, ⟨2,_⟩ => [1,1,0,0,3,3,4,0,0,0,0,3,1,1,3,3,1,1,3,3,3,3,4,2,2,2,2,0,0,0,3,1,1,1,0,1,1,1,1,0,0,0,1,0,0,1,1,1]
  | false, ⟨3,_⟩ => [1,1,0,0,3,3,1,1,1,4,0,0,0,0,3,1,1,3,3,1,0,0,0,0,1,1,1,0,1,2,1,1,1,1,0,0,0,0,1,1,0,1,1,1,1,0,0,0,1,0,0,1,1,1]
  | false, _ => [1,1,0,0,0,1,1,1,1,0,0,1,0,0,0,0,1,1,1,0,1,2,1,1,1,1,0,0,0,0,1,1,0,1,1,1,1,0,0,0,1,0,0,0,0,3,3,1,1,1,4,3,3,3,0,0,1,1,1]
  | true, ⟨0,_⟩ => [1,1,0,0,0,1,1,1,1,0,0,1,0,0,0,0,1,1,1,0,0,0,3,1,3,3,1,1,3,3,1,1,0,1,1,1,1,0,0,0,1,0,0,0,0,3,3,1,1,1,4,3,3,3,0,0,1,1,1]
  | true, ⟨1,_⟩ => [1,1,0,0,0,1,1,1,1,0,0,1,0,0,0,0,3,3,1,4,0,0,0,3,3,3,4,1,1,1,0,0,3,3,1,1,1,4,0,0,0,3,3,2,2,2,2,0,0,0,3,0,0,0,1,1,1]
  | true, ⟨2,_⟩ => [1,1,0,0,0,1,1,1,1,0,0,1,0,0,0,0,1,1,1,0,4,1,0,0,0,0,3,3,1,1,4,3,3,3,1,1,1,1,0,0,0,1,0,0,0,0,3,3,4,3,3,3,0,0,1,1,1]
  | true, ⟨3,_⟩ => [1,1,0,0,3,3,4,0,0,0,0,3,1,1,3,3,1,0,0,0,0,1,1,1,0,4,1,0,0,0,0,3,3,1,1,4,3,3,3,1,1,1,1,0,0,0,1,0,0,1,1,1]
  | true, _ => [1,1,0,0,3,3,1,1,1,4,0,0,0,0,3,1,1,3,3,1,0,0,0,0,1,1,1,3,3,3,1,1,1,0,3,3,0,0,1,1,0,1,1,1,1,0,0,0,1,0,0,1,1,1]

theorem aligned (b : Bool) : Sends (enter b) align (pulse b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem letter (i b : Bool) (d : Digit) :
    Sends (pulse b) (packet i d) (pulse b) (if i=b then [d] else []) := by
  apply Reel.sound
  cases i <;> cases b <;> decide +revert +kernel

theorem deliver (i b : Bool) (w : Tape) :
    Sends (pulse b) (w.flatMap (packet i)) (pulse b) (if i=b then w else []) := by
  induction w with
  | nil => simpa using Sends.empty (pulse b)
  | cons d w ih =>
    have e := (letter i b d).join ih
    by_cases h : i=b <;> simpa [h] using e

def select (f : Bool → Tape) :=
  align ++ (f false).flatMap (packet false) ++ (f true).flatMap (packet true)

theorem chosen (b : Bool) (f : Bool → Tape) :
    Sends (enter b) (select f) (pulse b) (f b) := by
  have e := ((aligned b).join (deliver false b (f false))).join (deliver true b (f true))
  cases b <;> simpa [select] using e

def dispatch (f : Bool → State) :=
  select (fun b => Drift.convert (finish b) (close b ++ [(f b).write]) (f b).ones)

theorem release (b : Bool) (f : Bool → State) :
    Sends (enter b ++ finish b) (dispatch f) (pulse b ++ (close b ++ [(f b).write]))
      (f b).ones :=
  (chosen b _).thenRun (Drift.realizes (finish b) (close b ++ [(f b).write]) (f b).ones
    (by cases b <;> rfl))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
