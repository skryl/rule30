import Rule30.BobbinLogicReturnWingsClear

/-! Read the second updated counter while carrying every unit of the
first. The histories preserve each carried two individually. The two
controller flanks contribute a different increment on each branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
open Drift (Sends)
open Action (act)
open Tap (fields)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6400000

def enter : Bool → Tape
  | false => [3,1,4,0]
  | true => [1,0,2,1]

def pulse : Bool → Tape
  | false => [3,3,4,1]
  | true => [1,4,4,3]

def close : Bool → Tape
  | false => [1,3,1,2,0,4,2,0,4,0,0,1,3,1,1,2,1,0,4,2,2,2,2,0,3,0,0,4,1,4,1,1]
  | true => [2,4,0,3,1,4,3,0,0,4,1,2,4,4,2,4,1,4,0,1,0,2,2,3,0,2,2,3,3,0,0,1]

def centre : Bool → Tape
  | false => [4,2,1,4,2,4,0,1,4,3,0,2,1,0,4,3,1,0,1,1,4,1,3,1,3,2,0,3,1,4,0,1,4,1,0,1,1]
  | true => [4,0,1,3,1,4,0,4,1,3,2,4,0,1,3,1,4,0,4,0,1,3,0,2,4,1,4,0,4,1,4,3,1,3,1,0,1]

def finish : Bool → Tape
  | false => [3,0,4,0,3,3,0,3,0,4,1,4,4,0,2,2,1,4,1,2,1,0,1,1,2,1,3,1,4,3,3,4,2]
  | true => [0,4,3,4,3,1,0,3,0,3,1,0,1,2,4,3,4,1,1,4,2,2,0,0,3,3,3,3,0,1,2,2,1]

def flow (b : Bool) : Tape := 0 :: (pulse b ++ close b)
def low (b : Bool) := if b then 3 else 0
def before (b : Bool) := if b then 2 else 1
def after (b : Bool) := if b then 0 else 3
def gain (b : Bool) := if b then 2 else 4

theorem west (b : Bool) :
    Sends (flow b) Tap.p (centre b) (Reel.ticks 2 (before b)) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem carry (b : Bool) : Sends (centre b) [2] (centre b) [2] := by
  apply Reel.sound
  cases b <;> decide +kernel

def edge (n : Nat) := Tap.s ++ Reel.ticks 3 n ++ Tap.t

theorem east (b : Bool) :
    Sends (centre b) (edge (low b)) (enter b ++ finish b) (Reel.ticks 2 (after b)) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem right {b : Bool} {n : Nat} (e : n%5=low b) :
    Sends (centre b) (edge n) (enter b ++ finish b) (Reel.ticks 2 (after b)) := by
  have g (v : Nat) : Sends (centre b) (edge (low b + 5*v)) (enter b ++ finish b)
      (Reel.ticks 2 (after b)) := by
    induction v with
    | zero => exact east b
    | succ v ih =>
      have h := Choice.gone3 (act (Tap.s ++ Reel.ticks 3 (low b + 5*v)) (centre b))
        (by intro t;have u := congrArg List.length t;rw [Action.length] at u
            cases b <;> contradiction)
      rw [Nat.mul_succ,←Nat.add_assoc,edge,Reel.ticks_add,
          ←List.append_assoc _ (Reel.ticks 3 (low b + 5*v))]
      exact Choice.insert h ih
  have h := g (n/5)
  rw [←e,Nat.mod_add_div] at h
  exact h

theorem keep {b : Bool} {n : Nat} (e : n%5=low b) (m : Nat) :
    Sends (flow b) (fields m n) (enter b ++ finish b) (Reel.ticks 2 (m+gain b)) := by
  have h := ((west b).join (Reel.copies (carry b) m)).join (right e)
  rw [show m+gain b=before b+m+after b by
    cases b <;> simp [gain,before,after] <;> omega]
  simpa only [fields,edge,Reel.ticks_add,List.append_assoc] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
