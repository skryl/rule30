import Rule30.BobbinLogicTailPush
import Rule30.BobbinLogicReturnCallsAgesDirectForm

/-! A 22-sweep conditional substitution on the five-rule source.
Fourteen fours and one phase one give a compact representation of
the inputs to the last seven sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
open Drift (Sends)
open Action (below)
open Ages.Fold (Same)
set_option Elab.async false
set_option maxRecDepth 15000

def front : Tape := List.replicate 14 4 ++ [1]

def decode (i : Digit) : Digit :=
  if i=0 then 2 else if i=1 then 3 else if i=2 then 4 else 1

def clean (w : Tape) := (3:Digit)∉w
instance (w : Tape) : Decidable (clean w) := by unfold clean;infer_instance

theorem one : ∀i : Digit,i≠3 → Ages.Fold.SendsTo front [i] front [decode i] := by
  unfold Ages.Fold.SendsTo Same
  decide +kernel

theorem all (w : Tape) (h : clean w) : Ages.Fold.SendsTo front w front (w.map decode) := by
  induction w with
  | nil => exact Ages.Fold.exactPath (Sends.empty _)
  | cons i w ih =>
    have a : i≠3 := by rintro rfl;exact h (by simp)
    exact (one i a).join (ih (fun b => h (List.mem_cons_of_mem _ b)))

variable {w s t z : Tape}
theorem sameBelow (a : Same w z) (n : s≠[]) : below w s=below z s := by
  cases s with
  | nil => exact False.elim (n rfl)
  | cons i s => rw [below,below,a.every]

theorem reduce (c : clean w) (n : s≠[]) (h : Sends s (w.map decode) t z) :
    Sends (front++s) w (front++t) z := by
  obtain ⟨e,y⟩ := all w c
  refine ⟨?_,?_⟩
  · rw [Action.extend,e,Normal.same y,h.1]
  rw [Action.below.append,sameBelow y n,h.2]

abbrev Data := List Bool

def symbol (b : Bool) : Tape := if b then [4] else [2]
def encode (w : Data) := w.flatMap symbol

def change : Bool → Bool → Data
  | false,false => [false,false,true]
  | false,true => [false]
  | true,false => [true,false]
  | true,true => [true]

def transform (b : Bool) (w : Data) := w.flatMap (change b)
def branch (b : Bool) : Tape := if b then [4,0,4,0,1,4,2] else [4,4,4,3,0,0,2]
def route (b : Bool) := front++branch b

theorem letter (b c : Bool) :
    Sends (route b) (symbol c) (route b) (encode (change b c)) := by
  apply Reel.sound
  cases b <;> cases c <;> decide +kernel

theorem data (b : Bool) (w : Data) :
    Sends (route b) (encode w) (route b) (encode (transform b w)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons c w ih =>
    have g := (letter b c).join ih
    simpa only [encode,transform,List.flatMap_cons,List.flatMap_append] using g

def before (b : Bool) : Tape := [2,if b then 1 else 0,2,0,1,2,3]
def after (b : Bool) : Tape := [2,if b then 2 else 1,2,1,4,3,4]
def left : Tape := [1,1,4,4,0,0,0,0,1,1,1,4,0,1,1,0,2,0,0,0,1,1,4,4,2,4,0,0,0,4,0,0,1,0,0,0,1,1]
def right : Tape := [1,1,1,0,1,1,4,4,2,1,0,0,0,2,0,0,1,4,4,2,0,1,1,1,1,0,0,2,0,4,0,0,2,0,1,0,0,0,1]

theorem enter (b : Bool) : Sends (front++before b) left (route b) [] := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

theorem exit (b : Bool) : Sends (route b) right (front++after b) [] := by
  refine reduce (by decide) (by cases b <;> decide) ?_
  apply Reel.sound
  cases b <;> decide +kernel

def body (w : Tape) := left++w++right

theorem through {b : Bool} (h : Sends (route b) w (route b) z) :
    Sends (front++before b) (body w) (front++after b) z := by
  simpa only [List.nil_append,List.append_nil] using ((enter b).join h).join (exit b)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
