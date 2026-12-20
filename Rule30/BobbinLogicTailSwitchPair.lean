import Rule30.BobbinLogicTailSwitchProgram

/-! Conditional output on the 22-sweep path. A single prepared word
prints either of two arbitrary streams, including different lengths.
It leaves the same branch available to the next block. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

def keep (b d : Bool) (w : Tape) := if b=d then w else []

def basis00 : Tape := [1,1,1,0,1,1,4,4,2,1,0,0,0,2,0,0,1,4,4,2,0,4,0,4,0,0,0,0,4,2,1,1,1,4,4,4,4,0,1,0,0,1,1,0,0,1,2,2,1,1,0,1,1,2,1,4,4,0,1,2,1,4,4,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem basis00_ok (b : Bool) : Sends (route b) basis00 (route b) (keep b false [0]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis10 : Tape := [1,1,1,0,1,1,4,4,2,1,0,0,0,2,0,0,1,4,4,2,0,1,1,1,4,2,4,2,1,4,2,4,0,0,0,0,4,4,4,0,0,0,0,1,0,0,0,1,1,2,0,4,2,1,1,0,1,1,1,0,0,1,2,1,4,4,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem basis10_ok (b : Bool) : Sends (route b) basis10 (route b) (keep b true [0]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis01 : Tape := [1,1,1,0,1,1,4,4,2,4,4,2,0,2,2,4,2,4,0,4,2,1,2,4,4,2,4,2,1,0,0,2,0,0,4,4,0,0,1,0,0,1,2,1,4,4,4,0,4,4,0,1,1,1,0,0,1,1,2,1,4,4,0,0,0,4,2,4,2,1,1,0,0,1,1]

theorem basis01_ok (b : Bool) : Sends (route b) basis01 (route b) (keep b false [1]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis11 : Tape := [1,1,1,0,1,1,4,4,2,1,0,0,0,2,0,0,1,4,4,2,1,0,1,1,2,1,4,4,2,1,1,0,0,0,1,4,2,0,2,1,1,2,0,2,0,4,4,2,4,2,1,4,4,0,0,1,1,1,4,4,4,0,2,1,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem basis11_ok (b : Bool) : Sends (route b) basis11 (route b) (keep b true [1]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis02 : Tape := [1,1,4,4,0,0,0,4,4,2,4,4,0,0,1,1,2,1,4,0,0,1,4,4,4,2,1,4,4,4,0,0,0,0,1,1,2,1,4,2,4,4,4,2,1,2,0,2,1,4,2,0,1,0,2,1,4,4,0,1,2,1,4,4,4,0,4,4,2,4,2,1,1,0,0,1,1]

theorem basis02_ok (b : Bool) : Sends (route b) basis02 (route b) (keep b false [2]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis12 : Tape := [1,1,1,0,1,1,4,4,2,1,0,0,0,2,0,0,1,4,4,2,0,0,0,0,4,0,0,1,1,2,1,4,0,1,4,0,0,0,0,4,4,0,0,0,4,4,2,4,4,4,4,0,4,0,0,4,2,1,4,4,4,0,0,0,4,0,0,1,0,0,0,1,1]

theorem basis12_ok (b : Bool) : Sends (route b) basis12 (route b) (keep b true [2]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis03 : Tape := [1,1,1,0,1,1,4,0,1,1,1,0,1,1,2,1,4,4,2,2,0,0,0,1,2,1,1,0,1,4,4,4,2,1,4,4,2,0,4,0,1,1,4,2,1,1,0,1,1,4,4,0,1,0,0,0,1,1,4,4,4,2,4,4,2,1,2,4,2,1,1,0,0,1,1]

theorem basis03_ok (b : Bool) : Sends (route b) basis03 (route b) (keep b false [3]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis13 : Tape := [1,1,1,0,1,1,4,4,2,4,4,2,0,2,1,4,2,4,0,2,1,4,4,0,0,1,0,2,1,1,0,1,4,4,2,0,2,1,1,0,1,1,4,0,4,0,1,1,1,0,0,1,1,4,4,4,2,1,4,0,0,0,4,2,4,2,1,1,0,0,1,1]

theorem basis13_ok (b : Bool) : Sends (route b) basis13 (route b) (keep b true [3]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis04 : Tape := [1,1,1,0,1,1,4,4,2,1,0,0,0,2,0,0,1,4,4,2,0,4,0,4,0,0,0,0,4,0,0,1,0,0,1,1,2,1,4,2,1,4,4,0,1,0,0,0,1,1,0,2,2,1,4,0,0,0,4,0,0,2,4,2,1,1,0,0,1,1]

theorem basis04_ok (b : Bool) : Sends (route b) basis04 (route b) (keep b false [4]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def basis14 : Tape := [1,1,1,0,1,1,4,4,2,4,4,2,1,4,4,2,0,0,1,4,4,0,0,2,0,0,0,0,1,1,1,4,4,2,1,4,2,0,4,0,0,4,2,0,2,4,2,1,1,0,0,1,1,4,4,4,2,1,4,4,0,0,0,4,2,4,2,1,1,0,0,1,1]

theorem basis14_ok (b : Bool) : Sends (route b) basis14 (route b) (keep b true [4]) := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def block (d : Bool) (i : Digit) : Tape :=
  if d then
    if i=0 then basis10 else if i=1 then basis11 else if i=2 then basis12 else
    if i=3 then basis13 else basis14
  else
    if i=0 then basis00 else if i=1 then basis01 else if i=2 then basis02 else
    if i=3 then basis03 else basis04

theorem block_ok (b d : Bool) (i : Digit) :
    Sends (route b) (block d i) (route b) (keep b d [i]) := by
  have h := (show ∀j : Digit,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i
  cases d <;> rcases h with rfl|rfl|rfl|rfl|rfl
  · exact basis00_ok b
  · exact basis01_ok b
  · exact basis02_ok b
  · exact basis03_ok b
  · exact basis04_ok b
  · exact basis10_ok b
  · exact basis11_ok b
  · exact basis12_ok b
  · exact basis13_ok b
  · exact basis14_ok b

def side (d : Bool) (w : Tape) := w.flatMap (block d)

theorem keep_append (b d : Bool) (i : Digit) (w : Tape) :
    keep b d (i::w) = keep b d [i] ++ keep b d w := by
  cases b <;> cases d <;> rfl

theorem side_ok (b d : Bool) (w : Tape) :
    Sends (route b) (side d w) (route b) (keep b d w) := by
  induction w with
  | nil =>
    rw [show keep b d []=[] by cases b <;> cases d <;> rfl]
    exact Sends.empty _
  | cons i w ih =>
    rw [keep_append]
    exact (block_ok b d i).join ih

def pair (f : Bool → Tape) := side false (f false) ++ side true (f true)

theorem pair_ok (b : Bool) (f : Bool → Tape) :
    Sends (route b) (pair f) (route b) (f b) := by
  have g := (side_ok b false (f false)).join (side_ok b true (f true))
  cases b <;> simpa only [pair,keep,if_true,if_false,Bool.false_eq_true,
    Bool.true_eq_false, List.append_nil,List.nil_append] using g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
