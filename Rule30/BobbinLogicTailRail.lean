import Rule30.BobbinLogicTailSwitch

/-! Two raw highs encode one selector. Each of the two complete
encodings returns the same clock. The rails are consumed, so the
new high and its complement must be generated within the slot. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 18000

def beat : Tape := front++[0,2,1,0,1,2,3]
def reset : Tape := front++[0,2,2,1,4,3,4]

def opening : Tape := [1,1,0,0,0]++left
def closing : Tape := right++[1,1,1,4,4,4,4]
def latch : Tape := [4,4,2,1,2,2,0,0,0,1,1,4,4,2,1,1,0,0,2,2]

def lead (b : Bool) := symbol (!b)++opening
def endBit (b : Bool) := closing++symbol b

theorem beginRail (b : Bool) : Sends beat (symbol (!b)++[1,1,0,0,0]) (front++before b) [] := by
  refine reduce (by cases b <;> decide) (by decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

theorem endRail (b : Bool) :
    Sends (front++after b) ([1,1,1,4,4,4,4]++symbol b) reset [] := by
  refine reduce (by cases b <;> decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

theorem readLeft (b : Bool) : Sends beat (lead b) (route b) [] := by
  rw [lead,opening,←List.append_assoc]
  exact (beginRail b).join (enter b)

theorem readRight (b : Bool) : Sends (route b) (endBit b) reset [] := by
  rw [endBit,closing,List.append_assoc]
  exact (exit b).join (endRail b)

theorem again : Sends reset latch beat [] := by
  refine reduce (by decide) (by decide) ?_
  apply Reel.sound
  decide +kernel

def slot (b : Bool) (w : Tape) := lead b ++ w ++ endBit b

theorem issued {w z : Tape} {b : Bool} (h : Sends (route b) w (route b) z) :
    Sends beat (slot b w) reset z := by
  simpa only [List.nil_append,List.append_nil] using ((readLeft b).join h).join (readRight b)

theorem closed {w z : Tape} {b : Bool} (h : Sends (route b) w (route b) z) :
    Sends beat (slot b w++latch) beat z := by
  simpa only [List.append_nil] using (issued h).join again

def batch (w : List (Bool × Data)) :=
  w.flatMap fun z => slot z.1 (encode z.2) ++ latch

def result (w : List (Bool × Data)) :=
  w.flatMap fun z => encode (transform z.1 z.2)

theorem independent (w : List (Bool × Data)) : Sends beat (batch w) beat (result w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons v w ih => exact (closed (data v.1 v.2)).join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
