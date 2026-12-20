import Rule30.BobbinLogicTailMirrorCarrySelect

/-! The two continuation tapes and their entering cursors can all be
chosen independently. Two short words adjust one write phase at a
time without leaving any extra descendants in either tape. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 5200000

def before (b : Bool) (p : Digit) : Tape :=
  if b then [0,1,1,p] else [2,3,2,p+4]

def leaving (b : Bool) (p : Digit) : Tape :=
  if b then [1,1,0,p] else [3,0,1,p]

def kick : Bool → Tape
  | false => [2,2,2,0,2,0,2,2,0,0,0,0,2,2,2,0,0,0,0,2,2,2,1,2,2,0,0,0,0,2]
  | true => [2,2,2,2,0,2,2,0,0,0,0,2,2,2,0,0,0,0,2,2,2,1,2,2,0,0,0,0,2]

def speed (a b : Bool) : Digit :=
  if a=b then if a then 4 else 1 else 0

theorem step (a b : Bool) (p : Digit) :
    Sends (before b p) (view b (kick a)) (before b (p+speed a b)) [] := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem finish (b : Bool) (p : Digit) :
    Sends (before b p) (view b rear) (leaving b p) [] := by
  apply Reel.sound
  cases b <;> decide +revert +kernel

theorem shift (a b : Bool) (p : Digit) (n : Nat) :
    Sends (before b p) (view b (rep (kick a) n)) (before b (p+phase n*speed a b)) [] := by
  induction n generalizing p with
  | zero =>
    rw [(show ∀p d : Digit,p+phase 0*d=p by decide) p]
    cases b <;> exact Sends.empty _
  | succ n ih =>
    rw [rep,append,phase.add]
    have e := (step a b p).join (ih (p+speed a b))
    rw [(show ∀p d x : Digit,p+d+x*d=p+(x+1)*d by decide) p] at e
    exact e

def tune (x y : Digit) := rep (kick false) (x-4).val++rep (kick true) (4-y).val

theorem tuneFor (x y : Digit) (b : Bool) :
    Sends (slot b) (view b (tune x y)) (before b (if b then y else x)) [] := by
  have a := (shift false b 4 (x-4).val).join
    (shift true b (4+phase (x-4).val*speed false b) (4-y).val)
  rw [show 4+phase (x-4).val*speed false b+phase (4-y).val*speed true b=
      if b then y else x by clear a;decide +revert,show before b 4=slot b by cases b <;> rfl] at a
  rw [tune,append]
  exact a

def states (f : Bool → State) :=
  front++body (fun b => (f b).ones)++tune (f false).write (f true).write++rear

theorem choose (f : Bool → State) (b : Bool) :
    Sends (entry b) (view b (states f)) (leaving b (f b).write) (f b).ones := by
  have a := tuneFor (f false).write (f true).write b
  rw [show (if b then (f true).write else (f false).write)=(f b).write by cases b <;> rfl] at a
  rw [states,append,append,append]
  simpa only [List.nil_append,List.append_nil] using
    (((beginAt b).join (dispatch b (fun i => (f i).ones))).join a).join (finish b (f b).write)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
