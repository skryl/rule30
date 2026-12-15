import Rule30.CompassQueueFlareLateCode
import Rule30.CompassQueueFlareLateSource

/-! One fixed presentation per length-only hold policy. Each suffix
symbol contributes one command. The physical diagnostic erases
the first symbol's contribution at tick 98 and preserves all others. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open CTS (initial next)
open ForwardLoom.Switch (Command build applyTo)
open ForwardLoom.Feed (state)
open Prefix (alarm)

def letter (b : Bool) : Command := fun s => if b then .first else s
def hold (k : Nat) := List.replicate k (id : Command)
def script (k : Nat → Nat) (n : Nat) (u : Word) := hold (k n)++u.map letter
def ops (k : Nat → Nat) (n : Nat) (u : Word) := build (script k n u)
def code (k : Nat → Nat) := encoding (ops k)
def deadline (k : Nat → Nat) (n : Nat) := 21736*(k n+(n-2))+59415

theorem neutral (k : Nat) (z : ForwardLoom.Switch.State) : (hold k).foldl applyTo z=z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hold,List.replicate_succ,List.foldl_cons];exact ih

theorem accept (u : Word) (z : ForwardLoom.Switch.State) :
    (u.map letter).foldl applyTo z=.first ↔ z=.first ∨ true∈u := by
  induction u generalizing z with
  | nil => simp
  | cons b u ih =>
    rw [List.map_cons,List.foldl_cons,ih,applyTo,letter,List.mem_cons]
    cases b <;> simp

variable (k : Nat → Nat)

theorem letters (n : Nat) (u : Word) : (ops k n u).length=4*(k n+u.length) := by
  rw [ops,ForwardLoom.Switch.length,script,List.length_append,hold,List.length_replicate,
    List.length_map]

variable (w : Word)
def gates := ops k w.length (w.drop 2)
def erase := Copy.flip (run ((code k).row w) 98) (coord (gates k w) 165)

theorem compiled :
    (gates k w).foldl ForwardLoom.Switch.act (state (active w))=.first ↔ true∈w := by
  rw [gates,ops,ForwardLoom.Switch.effect,script,List.foldl_append,neutral,accept]
  match w with
  | [] => simp [state,active]
  | [a] => cases a <;> simp [state,active]
  | a::b::u => cases a <;> cases b <;> simp [state,active]

theorem detector :
    Halts next target.marked (initial program w) ↔ alarm.eventually ((code k).row w) := by
  rw [code,fromWord,detects,←gates,compiled,language]

theorem positive (h : Halts next target.marked (initial program w)) :
    Flare.first ((code k).row w) (deadline k w.length) := by
  have g := (report _ w).1 ((compiled k w).mpr ((language w).mp h))
  rw [delayTime,gates,letters,List.length_drop,
    show 5434*(4*(k w.length+(w.length-2)))+59399+16=deadline k w.length
      by unfold deadline;omega] at g
  rw [code,fromWord]
  exact g

theorem silent (g : ¬Halts next target.marked (initial program w)) :
    ∀ t,¬alarm.fires (run ((code k).row w) t) :=
  fun t h => g ((detector k w).mpr ⟨t,h⟩)

theorem empty : ∀ t,¬alarm.fires (run ((code k).row []) t) :=
  silent k [] (runOff 0 [] (by simp))

theorem erased : alarm.eventually (erase k w) ↔ true∈w.drop 1 := by
  rw [erase,code,fromWord]
  change alarm.eventually (edited (gates k w) w) ↔ _
  rw [diagnostic,gates,ops,ForwardLoom.Switch.effect,script,List.foldl_append,neutral,accept]
  match w with
  | [] => simp [state,other]
  | [a] => simp [state,other]
  | a::b::u => cases b <;> simp [state,other]

theorem counterfactual :
    alarm.eventually (erase k (true::w)) ↔
      alarm.eventually ((code k).row (false::w)) := by
  rw [erased,←detector,language]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
