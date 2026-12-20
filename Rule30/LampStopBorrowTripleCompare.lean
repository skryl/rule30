import Rule30.LampStopBorrowTripleStation

/-!
A diagnostic change to a single generated control site after any
program prefix controls the suffix all the way to the stationary
detector. The installation, observation window and date are identical
with and without the change.
-/
namespace Rule30.LampStop.Borrow.Triple.Chain
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open Diagonal (Tape)

def edit (x : Row) (c : Bool) (p s : List Job) (b : Bool) :=
  put (run (station x c (p++s)) (ticks p)) (seam (origin (p++s)) p+1) b

theorem handoff {x : Row} {j : Int} {c : Bool} {p : List Job} {u : Tape}
    (h : ∀n,Port x j c (code p (pack u n))) :
    (∀n,readAt x (j+drift p-1) (ticks p+n)=u n) ∧
      readAt x (j+drift p+1) (ticks p)=(false,eval c p) := by
  constructor
  · intro n
    have e := (step (h (n+1))).data n (by simp)
    rw [seam,Nat.zero_add,show j+drift p-↑(ticks p)-1=j+drift p-1-↑(ticks p) by omega,
      later,pack_get] at e
    exact e
  · have e := (step (h 0)).live
    rw [seam,show j+drift p-↑(ticks p)+1=j+drift p+1-↑(ticks p) by omega,later,Nat.add_zero] at e
    exact e

theorem ticks_append (p s : List Job) : ticks (p++s)=ticks p+ticks s := by
  induction p with
  | nil => simp [ticks]
  | cons a p ih => simp [ticks] at *;rw [ih,Nat.add_assoc]
theorem drift_append (p s : List Job) : drift (p++s)=drift p+drift s := by
  induction p with
  | nil => simp [drift]
  | cons a p ih => simp [drift] at *;rw [ih,Int.add_assoc]

theorem live (x : Row) (c : Bool) (p s : List Job) (b : Bool) (n : Nat) :
    Port (edit x c p s b) (seam (origin (p++s)) p) b
      (code s (pack (Landing.post (date (p++s))) n)) :=
  (reach (p:=p) (u:=s) (prepared (origin (p++s)) x c (p++s)
    (Landing.post (date (p++s))) n)).write b

theorem changed (x : Row) (c : Bool) (p s : List Job) (b : Bool) :
    Landing.Boundary (edit x c p s b) (date (p++s)) (ticks s+1) (eval b s) := by
  obtain ⟨a,f⟩ := handoff (live x c p s b)
  apply Landing.connect a f
  rw [seam,origin,Landing.origin,drift_append,date,ticks_append]
  omega

theorem diagnostic (x : Row) (c : Bool) (p s : List Job) (b : Bool) (t : Nat) :
    detector.fires (run (edit x c p s b) t) ↔
      t+ticks p=Dock.date (date (p++s)) ∧ eval b s=true :=
  (changed x c p s b).detect (k:=ticks p) (by rw [date,ticks_append];omega) t

end Rule30.LampStop.Borrow.Triple.Chain
