import Rule30.QuickStopFreeLookResult
import Rule30.QuickStopQueueResult
import Rule30.QuickStopBinaryResult
import Rule30.QuickStopShelfResult

/-! The three existing families give exact tests for the warning
against raw moving parses. A timing match alone cannot establish
causation from a late or distant head. -/
namespace Rule30.Quick.Stop.Free.Port.Look
open Rotor.Front.Pair.Compass.Queue.Binary (Report)
open Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway (Tape)

theorem short (s : Tape) (t : Nat) :
    flag (Queue.start s) t ↔
      (∃ i,(Queue.clock s).RawReport [1,0,0] 1 i 0) ∧ t=Queue.date s-43 := by
  have u : 76≤Queue.date s := by
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
  rw [dated (Queue.ready s) u (Queue.exact s),(Queue.firstReport s).2.2]

theorem pairs (s : Pairs.Tape) (t : Nat) :
    flag (Pairs.start s) t ↔
      (∃ i,Report (Pairs.clock s) [0,2] 0 i 0) ∧ t=Pairs.date s-43 := by
  have u : 76≤Pairs.date s := by
    cases s with
    | empty => decide
    | four b c => cases b <;> cases c <;> decide
    | five b c d => cases b <;> cases c <;> cases d <;> decide
  rw [dated (Pairs.ready s) u (Pairs.exact s),(Pairs.firstReport s).2.2]

theorem shelf (s : Shelf.Tape) (t : Nat) :
    flag (Shelf.start s) t ↔
      (∃ i,Report (Shelf.outerClock s) [0,2] 0 i 0) ∧ t=Shelf.date s-43 := by
  have u : 76≤Shelf.date s := by
    have v := Shelf.bounds s
    unfold Shelf.date;omega
  rw [dated (Shelf.ready s) u (Shelf.exact s),(Shelf.firstReport s).2.2.1,Shelf.live]

theorem generated :
    flag (Queue.start Queue.child) 605 ∧
    flag (Pairs.start Pairs.early) 1276 ∧ flag (Pairs.start Pairs.later) 1067 := by
  rw [short,pairs,pairs,←(Queue.firstReport _).2.2,←(Pairs.firstReport _).2.2,
    ←(Pairs.firstReport _).2.2]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

end Rule30.Quick.Stop.Free.Port.Look
