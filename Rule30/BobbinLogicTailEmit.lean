import Rule30.BobbinLogicTailRail

/-! An ordinary 4 emits the selected bit in both cases. A shared
64-high block emits its complement. Five fixed words can also print
an arbitrary continuation without knowing the live selector. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

def print0 : Tape := [1,1,1,0,1,1,4,4,2,4,4,2,0,1,1,4,4,0,0,4,4,4,0,0,0,1,1,1,4,4,4,4,0,0,1,4,0,0,0,4,2,1,2,4,4,4,2,0,0,4,4,4,0,0,2,0,4,4,0,1,0,0,0,1,1,0,0,2,1,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem print0_ok (b : Bool) : Sends (route b) print0 (route b) [0] := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def print1 : Tape := [1,1,1,0,1,1,4,4,2,1,0,0,0,2,0,0,1,4,4,2,0,0,0,0,4,0,1,1,2,1,4,0,2,0,4,4,4,2,2,0,1,1,0,0,0,1,1,2,1,4,0,0,0,4,4,2,1,0,0,0,1,1,1,0,0,0,1,2,1,4,4,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem print1_ok (b : Bool) : Sends (route b) print1 (route b) [1] := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def print2 : Tape := [1,1,4,4,4,0,4,4,2,0,0,0,4,4,4,2,4,0,0,1,1,2,1,4,2,4,0,1,1,1,2,1,4,2,1,4,4,4,0,1,0,0,0,1,1,1,0,0,1,2,1,4,4,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem print2_ok (b : Bool) : Sends (route b) print2 (route b) [2] := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def print3 : Tape := [1,1,1,0,1,1,4,4,2,1,2,4,4,0,2,0,2,1,1,0,0,1,1,4,4,4,2,1,4,4,0,1,0,0,0,1,2,1,2,1,1,0,1,1,1,0,0,1,2,1,4,4,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem print3_ok (b : Bool) : Sends (route b) print3 (route b) [3] := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def print4 : Tape := [1,1,4,4,0,0,4,4,2,1,4,0,2,0,0,0,1,2,0,2,1,4,4,4,0,1,0,0,0,1,1,4,0,0,0,1,1,0,0,0,2,0,0,0,0,1,4,2,1,4,4,4,0,0,0,0,4,0,0,1,0,0,0,1,1]

theorem print4_ok (b : Bool) : Sends (route b) print4 (route b) [4] := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def mirror : Tape := [1,1,1,0,1,1,4,2,2,1,0,0,0,2,0,0,1,4,4,2,0,1,1,1,1,0,2,4,0,4,0,0,4,2,0,2,2,1,4,0,0,0,4,4,0,1,1,1,0,0,0,0,2,0,0,1,4,2,1,1,0,0,1,1]

theorem mirror_ok (b : Bool) : Sends (route b) mirror (route b) (symbol (!b)) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def emit (d : Digit) : Tape :=
  if d=0 then print0 else if d=1 then print1 else if d=2 then print2 else
  if d=3 then print3 else print4

theorem emit_ok (b : Bool) (d : Digit) : Sends (route b) (emit d) (route b) [d] := by
  have h := (show ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) d
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact print0_ok b
  · exact print1_ok b
  · exact print2_ok b
  · exact print3_ok b
  exact print4_ok b

def write (w : Tape) := w.flatMap emit

theorem write_ok (b : Bool) (w : Tape) : Sends (route b) (write w) (route b) w := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih => exact (emit_ok b i).join ih

theorem direct (b : Bool) : Sends (route b) [4] (route b) (symbol b) := by
  cases b
  · exact letter false true
  exact letter true true

def logic (f : Bool → Bool) :=
  if f false then (if f true then print4 else mirror)
  else (if f true then [4] else print2)

theorem logic_ok (b : Bool) (f : Bool → Bool) :
    Sends (route b) (logic f) (route b) (symbol (f b)) := by
  cases b <;> cases h : f false <;> cases k : f true <;>
    rw [logic,h,k]
  · exact print2_ok false
  · exact direct false
  · exact mirror_ok false
  · exact print4_ok false
  · exact print2_ok true
  · exact direct true
  · exact mirror_ok true
  exact print4_ok true

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
