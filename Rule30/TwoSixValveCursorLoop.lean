import Rule30.TwoSixValveCursorRun

/-!
The stored loop selects a whole command by one stationary bit.
The command alternatives are fixed before that bit is sampled.
The same pair of increasing position counters works on both
futures. The selected halt status is the following label's status.
-/
namespace Rule30.Two.Six.Valve.Cursor
open Relay.Loop (table start entry source contact destination)
open Ray (Table Label)
open Log (Entry)

variable {m : Nat} {p : Table m} {z : Entry m} {u : Machine m}

theorem Ready.choice (h : Ready u p z) (e : Bool) :
    let r := (Relay.station u.board).out
    (step u e).layout.command=
      (options p u.layout.command.1 r).pick (Echo.sample r e) := by
  simp only [step,h.table,h.fit.issue,Ticket.update,prepare,Ticket.sample,Echo.context,Echo.sample]

theorem Ready.selected (h : Ready u p z) (e : Bool) :
    (step u e).layout.command.1=(Finite.step p (Relay.next p z e)).1 := by
  rw [(h.forward e).fit.move]
  rfl

theorem Ready.same_lengths (_h : Ready u p z) :
    (step u false).layout.count=(step u true).layout.count ∧
      (step u false).layout.width=(step u true).layout.width ∧
      u.layout.count<(step u true).layout.count ∧
      u.layout.width<(step u true).layout.width := by
  simp only [step,Ticket.update,prepare,Layout.first,true_and]
  omega

namespace Loop

def machine (k : Nat) := state table start (2*k)
def fork (k : Nat) (e : Bool) := step (machine k) e
def choices (k : Nat) := options table (machine k).layout.command.1 (contact k)
def selected (e : Bool) : Command 2 := if e then (2,.stay) else (0,.half)

theorem ready (k : Nat) : Ready (machine k) table (entry k) := (orbit table start _).1

theorem board (k : Nat) : (machine k).board=source k := (orbit table start _).2

theorem result (k : Nat) (e : Bool) : (fork k e).layout.command=selected e := by
  have a := Relay.Loop.record k e
  simp only [Finite.view,Six.encode,State.mk.injEq] at a
  rw [fork,((ready k).forward e).fit.move,a.1,a.2]
  cases e <;> rfl

theorem wired (k : Nat) (e : Bool) :
    (choices k).pick (Echo.sample (contact k) e)=selected e := by
  have t := (ready k).choice e
  dsimp only at t
  rw [board] at t
  exact t.symm.trans (result k e)

theorem either (k : Nat) (b : Bool) :
    (choices k).pick b=selected (Echo.polarity (contact k) ^^ b) := by
  have f (e : Bool) := Echo.observed k e
  by_cases z : b=Echo.sample (contact k) true
  · rw [z,wired]
    exact congrArg selected (f true).symm
  have a := Echo.distinct (contact k)
  have u := (show ∀ b x y : Bool, b≠x → x≠y → b=y by decide) _ _ _ z a
  rw [u,wired]
  exact congrArg selected (f false).symm

theorem physical (k : Nat) (e : Bool) (n : Nat) :
    (iterateSource advance (fork k e) n).board=Relay.Loop.row k e n := by
  rw [fork,(((ready k).forward e).orbit n).2,(ready k).board,board]
  rfl

theorem persistent (k : Nat) (e : Bool) (n : Nat) :
    stop (iterateSource advance (fork k e) n) ↔ e=true := by
  have h := (((ready k).forward e).orbit n).1
  have d := (h.fit.active.next).ready.halt
  have g := Relay.Loop.persistent k e (n+1)
  have a := physical k e n
  rw [Relay.Loop.row] at a
  rw [Relay.Loop.row,Log.next_step,←a,fork,d] at g
  rw [stop,fork,h.table,h.fit.move]
  have f : Finite.stopped table (Finite.step table
      (iterateSource (Finite.step table) (Relay.next table (entry k) e) n)) ↔ e=true := by
    simpa using g
  exact f

end Loop
end Rule30.Two.Six.Valve.Cursor
