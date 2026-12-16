import Rule30.QueueVetoLastSteps

/-! A total simulation at rank 4i+1 including the absorbing
empty configuration. The immediately preceding launch exists
even for empty input. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192

variable {p : Program} {w : Word}

def snapshot (s : Config p) := stage p s.phase 1 (code s.tape)

theorem snapshot_next (s : Config p) :
    next (next (next (next (snapshot s))))=snapshot (next s) := by
  cases s with
  | mk i t =>
    cases t with
    | nil => rfl
    | cons b v =>
      change next (next (next (next (stage p i 1 (code (b::v))))))=_
      rw [←one,four]
      exact one p (rot (p:=p) i) (append p i b v)

theorem simulated (p : Program) (w : Word) (n : Nat) :
    path p w (4*n+1)=snapshot (state p w n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,path_next,path_zero]
    exact one p _ _
  | succ i ih =>
    rw [show 4*(i+1)+1=4*i+1+1+1+1+1 by omega,path_next,path_next,path_next,
      path_next,ih,snapshot_next,successor]

theorem stopped (p : Program) (w : Word) (n : Nat) :
    halted (path p w (4*n+1)) ↔ halted (state p w n) := by
  rw [simulated]
  exact empty _

theorem absorbed {s : Config p} (h : halted s) : next s=s := by
  unfold next
  rw [show s.tape=[] from h]

theorem stays {i j : Nat} (h : halted (state p w i)) (l : i≤j) :
    halted (state p w j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := ih (by omega)
    rw [←Nat.add_assoc,successor,absorbed a]
    exact a

theorem running {i : Nat} (h : ¬halted (state p w i)) : live p w (i+1) :=
  fun _ l e => h (stays e (by omega))

theorem through (m : Nat) (h : live p w m) :
    live (expand p) (input w) (4*m+1) := by
  apply running
  change ¬halted (path p w (4*m))
  rw [path_lift p h]
  intro e
  cases e

theorem halting (p : Program) (w : Word) :
    Halts next halted (initial (expand p) (input w)) ↔ Halts next halted (initial p w) := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,(stopped p w m).mp (stays (p:=expand p) (i:=m) (w:=input w) h (by omega))⟩
  rintro ⟨m,h⟩
  exact ⟨4*m+1,(stopped p w m).mpr h⟩

end Rule30.QueueVeto.Last
