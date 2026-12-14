import Rule30.WatchDuetRun

/-!
A final map can send any chosen predicate to the low register.
A stationary 01 test then recognizes all four-state automata.
Any stationary continuation can instead use the returned bit.
-/
namespace Rule30.Watched.Control.Motion.Duet

open Store FeedRail
open Twelve.Guard (deadline)

def send (a : State → Bool) : Map := fun i => if a i then 1 else 0
def select (fs : List Map) (a : State → Bool) := fs++[send a]
def ready (fs : List Map) (a : State → Bool) := deadline (duration (select fs a))
def readout (fs : List Map) (a : State → Bool) (x : Nat) (ops : List Instruction) :=
  full (text (select fs a)) x ops

variable {x : Nat} {i : State}

theorem read (fs : List Map) (a : State → Bool) (i : State) :
    first (compute (select fs a) i)=a (compute fs i) := by
  induction fs generalizing i with
  | nil =>
    change first (send a i)=a i
    rw [send];cases a i <;> rfl
  | cons f fs ih =>
    rw [select,List.cons_append,compute,compute]
    exact ih _

theorem loaded (h : Holds x i) (fs : List Map) (a : State → Bool) (cs : List Nat) :
    let z := text (select fs a)
    Held (answer z x) (a (compute fs i)) ∧
      Gap (load z x cs) (ready fs a) (input cs (answer z x)) := by
  obtain ⟨u,v⟩ := run_ok h (select fs a)
  rw [←read fs a i]
  exact deliver u v.tag _

theorem programmed (fs : Code (List Map)) (a : Code (State → Bool))
    (x : Code Nat) (ops : Code (List Instruction)) (w : List Bool) :
    let m := fun v => text (select (fs v) (a v))
    let n := fun v => origin (m v)
    let c := fun v => driver (m v) (ops v)
    let d := fun v => extent (m v) (ops v)
    (FeedRail.encoding n d c x).row w=readout (fs w) (a w) (x w) (ops w) :=
  Motion.programmed _ x ops w (lengths _).2.2.2

theorem schedule (h : Holds x i) (fs : List Map) (a : State → Bool)
    (ops : List Instruction) :
    match verdict ops (a (compute fs i)) with
    | none => ¬alarm.eventually (readout fs a x ops)
    | some n => First (readout fs a x ops) (ready fs a+(100*n+1)) := by
  obtain ⟨u,v⟩ := run_ok h (select fs a)
  rw [←read fs a i]
  exact Motion.schedule u v.tag ops

theorem accepts (h : Holds x i) (fs : List Map) (a : State → Bool) :
    if a (compute fs i) then First (readout fs a x []) (ready fs a+1)
    else ¬alarm.eventually (readout fs a x []) := by
  have z := schedule h fs a []
  cases u : a (compute fs i) <;> rw [u] at z <;> exact z

end Rule30.Watched.Control.Motion.Duet
