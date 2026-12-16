import Rule30.PentaSpliceBellSteps

/-! The accepting pair is followed by an empty tape. A rejecting
pair starts the fixed word cycle. That cycle is read from the silent
heartbeat, using phases that depend only on the remaining zero count. -/
namespace Rule30.Penta.Splice.Bell.Tag
open Rotor.Front.Pair.Compass.Queue.Flare
open CTS (Config halted)
set_option Elab.async false
variable {u : Program} {x : Row} {k r m : Nat} {d : Bool}

def waitAt (m r : Nat) := 11*m+flightTime 0-2+(if r=0 then 1 else 0)

def Resting (x : Row) :=
  ¬rings x ∧ ∀t,run x t 2=Column.Heartbeat.high 0 t

theorem rest (h : Ready x u d) (e : stateAt u d=false) : Resting x := by
  have g := send h
  have q := Pin.shut (Pin.ready _) g.1 (g.2.trans e)
  exact ⟨q,Column.Heartbeat.forever ((Pin.ready _).ready g.1) q⟩

theorem retryHead (h : Resting x) (u : Program) (m r : Nat) :
    (retry u r).tape.head?=some (run x (waitAt m r) 2) := by
  have e := Column.Heartbeat.phase 0 m
  rw [h.2]
  cases r with
  | zero =>
    rw [show waitAt m 0=11*m+flightTime 0-1 by unfold waitAt flightTime;simp,e.2]
    rfl
  | succ r =>
    rw [show waitAt m (r+1)=11*m+flightTime 0-2 by simp [waitAt],e.1]
    change (repeatWord (r+1)).head?=some false
    rw [repeatWord,List.replicate_succ];rfl

theorem retryLater (m a b : Nat) : waitAt m a<waitAt (m+1) b := by
  unfold waitAt flightTime
  split <;> split <;> omega

theorem startLater (n : Nat) (u : Program) :
    65*n+1<waitAt (65*n+1) (last u) := by
  unfold waitAt flightTime;split <;> omega

inductive Rel (u : Program) : Config (program u) → Row → Prop
  | even {x : Row} {d : Bool} {k : Nat} (h : Ready x u d) (l : k≤u.length) :
      Rel u (stage u k (saved u k d)) (run x (65*k))
  | odd {x : Row} {d : Bool} {k : Nat} (h : Ready x u d) (l : k≤u.length) :
      Rel u (CTS.next (stage u k (saved u k d))) (run x (65*k+1))
  | empty {x : Row} (e : rings x) : Rel u (cfg u 0 []) x
  | again {x : Row} {m r : Nat} (h : Resting x) (l : r≤last u) :
      Rel u (retry u r) (run x (waitAt m r))

variable {c : Config (program u)}

theorem observed (z : Rel u c x) (l : ¬halted c) :
    ∃j : Int,c.tape.head?=some (x j) := by
  cases z with
  | even h a =>
    have q := (ordinaryHeads h a).1
    rw [reached a] at q
    exact ⟨_,q⟩
  | odd h a =>
    have q := (ordinaryHeads h a).2
    rw [nextAt,reached a] at q
    exact ⟨_,q⟩
  | empty => exact False.elim (l rfl)
  | again h a => exact ⟨2,retryHead h _ _ _⟩

theorem finish (z : Rel u c x) (e : halted c) : Prefix.alarm.eventually x := by
  rw [Prefix.hears]
  change c.tape=[] at e
  cases z with
  | even => contradiction
  | @odd y d k h a =>
    have g := (head u k (saved u k d)).2
    rw [e] at g
    contradiction
  | empty h => exact h
  | again h a =>
    change repeatWord _=[] at e
    simp [repeatWord] at e

end Rule30.Penta.Splice.Bell.Tag
