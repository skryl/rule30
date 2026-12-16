import Rule30.CyclicScanHubRoute
import Rule30.CyclicScanDuetChain
import Rule30.CyclicScanEchoHeads

/-! Serial composition with independently chosen Duet and Braid inputs.
A nonempty Duet list has the extra high guard for a direct majority chain. -/
namespace Rule30.CyclicScan.Hub
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

/-- The three lists are independent. Any can be empty. -/
structure Board where
  pins : List Bool
  ops : List Bus.Op
  rounds : List Step

namespace Board
def startAt (v : Board) (s : Nat) := s+9*v.pins.length+16*v.ops.length
def done (v : Board) (s : Nat) := v.startAt s+duration v.rounds
def result (v : Board) (d : Bool) := Bus.fold v.ops (Duet.fold v.pins d)
def fire (v : Board) (b d : Bool) := b=true ∨ fold v.rounds (v.result d)=true
def entry (v : Board) (n : Nat) := east n v.rounds+14*↑v.ops.length
def origin (v : Board) (n : Nat) := v.entry n+7*↑v.pins.length
def stage (v : Board) (n : Nat) (b : Bool) :=
  Bus.prepare (v.entry n) v.ops (ground n b v.rounds)
def slots (v : Board) (n : Nat) (b : Bool) :=
  Duet.prepare (v.origin n) v.pins (v.stage n b)

theorem reserved (v : Board) (n : Nat) (b : Bool) :
    ground n b v.rounds (v.entry n-14*↑v.ops.length-1)=false := by
  rw [entry,Int.add_sub_cancel]
  exact low _ _

theorem ready (v : Board) (n : Nat) (b : Bool) :
    v.stage n b (v.origin n-7*↑v.pins.length-1)=false := by
  rw [origin,Int.add_sub_cancel]
  exact Bus.prepare.reserve _ _ _ (v.reserved _ _)

theorem guarded (v : Board) (n : Nat) (b : Bool) : v.slots n b (v.origin n-1)=false :=
  Duet.prepare.reserve _ _ _ (v.ready _ _)

theorem acceptsVote (v : Board) (n : Nat) (b : Bool) (p : v.pins≠[]) :
    v.slots n b (v.origin n-2)=true := by
  rw [slots]
  cases k : v.pins with
  | nil => exact (p k).elim
  | cons a u => exact Duet.high _ _ _

end Board

variable {v : Board} {n s : Nat} {x : Row} {d b : Bool}

theorem Entry.logic (h : Entry (run x s) (v.origin n) (v.slots n b) d) :
    Entry (run x (s+9*v.pins.length)) (v.entry n) (v.stage n b) (Duet.fold v.pins d) := by
  have q := Duet.Entry.through h (v.ready _ _)
  rw [Board.origin,Int.add_sub_cancel] at q
  rw [run_add]
  exact q

theorem Entry.relay (h : Entry (run x s) (v.origin n) (v.slots n b) d) :
    Entry (run x (v.startAt s)) (east n v.rounds) (ground n b v.rounds) (v.result d) := by
  have q := Bus.Entry.through h.logic (v.reserved _ _)
  rw [Board.entry,Int.add_sub_cancel] at q
  rw [Board.startAt,run_add]
  exact q

theorem Entry.vote {cs : List Vote.Pins} (p : v.pins≠[])
    (h : Entry (run x s) (v.origin n+15*↑cs.length)
      (Vote.prepare (v.origin n+15*↑cs.length) cs (v.slots n b)) d) :
    Entry (run x (v.startAt (s+15*cs.length))) (east n v.rounds)
      (ground n b v.rounds) (v.result (Vote.fold cs d)) := by
  have q := Vote.Ready.through h (by rw [Int.add_sub_cancel,v.acceptsVote _ _ p])
  rw [Int.add_sub_cancel,←run_add] at q
  exact Entry.relay q

end Rule30.CyclicScan.Hub
