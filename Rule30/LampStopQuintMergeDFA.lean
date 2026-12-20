import Rule30.LampStopQuintMergeAlarm
import Rule30.LampStopQuintMergeCode

/-!
A five-state automaton over any alphabet. Each transition uses exactly
14 commands and the output test uses another 14. The installer processes
each letter independently of the initial and running states.
-/
namespace Rule30.LampStop.Quint.Merge.DFA
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {α : Type} {x : Row} {v w : List α} {j : Int} {s : State}

structure Machine (α : Type) where
  transition : α → State → State
  accept : State → Bool

variable (m : Machine α)

def execute (v : List α) (s : State) := v.foldl (fun r a => m.transition a r) s
def script (v : List α) := v.flatMap (fun a => code (m.transition a))
def finish := code (fun r => if m.accept r then 3 else 1)
def program (v : List α) := script m v ++ finish m
def board (v : List α) (s : State) := Alarm.row (program m v) s true

theorem duration (v : List α) : (script m v).length=14*v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [script,List.flatMap_cons,List.length_append,List.length_cons,
      Merge.length] at *; omega

theorem evaluate (v : List α) (s : State) : eval (script m v) s=execute m v s := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih =>
    change eval (code (m.transition a) ++ script m v) s=execute m v (m.transition a s)
    rw [eval_append,correct,ih]

theorem time (v : List α) : (program m v).length=14*v.length+14 := by
  rw [program,List.length_append,duration,finish,Merge.length]

theorem split (v w : List α) : program m (v ++ w)=script m v ++ program m w := by
  rw [program,program,script,script,script,List.flatMap_append,List.append_assoc]

def due (n : Nat) := 420*n+427
def site (n : Nat) := Alarm.port (due n) (14*n+14)

theorem arrival (v : List α) : Alarm.time (program m v).length=due v.length := by
  rw [time,Alarm.time,due];omega

theorem prefix_run (v w : List α) (s : State) :
    Fits (run (board m (v ++ w) s) (420*v.length))
      (Alarm.port (due (v ++ w).length) (14*w.length+14))
      (Alarm.board (due (v ++ w).length) true (program m w) (execute m v s)) := by
  rw [board,Alarm.row,arrival,split,←evaluate,←time,
    show 420*v.length=30*(script m v).length by rw [duration];omega]
  exact Alarm.run_prefix (fun _ _ => rfl)

theorem reports (v : List α) (s : State) (t : Nat) :
    detector.fires (run (board m v s) t) ↔
      t=Dock.date (due v.length) ∧ m.accept (execute m v s)=true := by
  rw [board,Alarm.fires,arrival,program,eval_append,evaluate,finish,correct]
  cases m.accept (execute m v s) <;> simp

theorem stock (v : List α) (s : State) :
    HiddenTile.Restart.Past (board m v s) (Alarm.cutoff (due v.length) (14*v.length+14)) ∧
    (∀i,site v.length<i → board m v s i=false) ∧
    ∀r i,i<site v.length-13 → board m v s i=board m v r i := by
  have e := Alarm.exterior (program m v) s true
  rw [arrival,time] at e
  exact e

end Rule30.LampStop.Quint.Merge.DFA
