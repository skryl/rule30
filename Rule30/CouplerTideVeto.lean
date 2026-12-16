import Rule30.CouplerTidePrefix

/-! Changing the delivery cell alone invalidates all corresponding
parses on the actual launch and reverses the alarm. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

open Column.Heartbeat (intact pulse breaks)

def edit (n : Nat) (empty b : Bool) :=
  Copy.flip (run (board n empty b) (date n empty)) (pin n empty)

def changed (n : Nat) (empty : Bool) : Row :=
  fun i => edit n empty true (i+↑(date n empty))

variable (n : Nat) (empty : Bool)

theorem toggle :
    Rightmost (changed n empty) ((clock n empty true).row (duration n empty))
      ((clock n empty true).tap (rank n empty+1)) := by
  have s (i : Int) : (clock n empty true).row (duration n empty) i=
      run (board n empty true) (date n empty) (i+↑(date n empty)) := rfl
  have p := alignment n empty true
  constructor
  · rw [s,changed,edit,Copy.flip,if_pos p]
    exact fun h => (Bool.not_eq_self _).mp h
  intro i h
  rw [s,changed,edit,Copy.flip,if_neg (by omega)]

theorem entered :
    (clock n empty true).E+duration n empty=Binary.age (rank n empty) (expected empty) := by
  have z := age n true (rank n empty) (fun _ => (enough n empty).2)
  rw [reached] at z
  have a := actual n empty
  rw [atTick,date] at a
  rw [show (clock n empty true).E=base n true from rfl]
  omega

theorem noFinalZero (k : Nat) (w : Word) :
    ¬Binary.parse (clock n false true) 3 (changed n false) k (false::w)=true :=
  Binary.noHead (show (clock n false true).E+duration n false=Binary.age (last n)
    (false::[]) from entered n false) (toggle n false) k w

theorem noEmpty (k : Nat) :
    ¬Binary.parse (clock n true true) 3 (changed n true) k []=true :=
  Binary.noEmpty (show (clock n true true).E+duration n true=Binary.age (finish n)
    [] from entered n true) (toggle n true) k

theorem cancel :
    intact (edit n empty true) ∧
    ∀ t,run (edit n empty true) t 2=pulse (date n empty+t) := by
  rw [edit,board,pin,←launch]
  exact Dispatch.veto _ _ _ _ _ (enough n empty).1

theorem force :
    breaks (edit n empty false) (Dispatch.delay (date n empty)) := by
  rw [edit,board,pin,←launch,ages]
  exact Dispatch.force _ _ _ _ _ (enough n empty).1

theorem quietTrace (t : Nat) :
    run (edit n empty true) t 2=run (board n empty false) (date n empty+t) 2 := by
  rw [(cancel n empty).2,(quiet n empty).2]

end Rule30.Coupler.Tide
