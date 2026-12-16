import Rule30.ForwardLoomBobbinMatrixHeader

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! The external reader obtains the size and every raw input
by fixed addresses on the same row as the stationary tester. -/
def Report (x : Row) (k t : Nat) :=
  ∃n c, Header x n ∧ (c : Fast.Clock).x=x ∧ c.d=beginAt n ∧ c.P=256 ∧
    c.E=Binary.age 0 (tape x n) ∧ Port.Stop c k t

def reader (x : Row) := ∃k t,Report x k t

theorem firstTime (w : Word) (k t : Nat) :
    Report (board w) k t ↔ Port.FirstEmpty w k ∧ t=Binary.elapsed source w k := by
  constructor
  · rintro ⟨n,c,h,a,b,_,e,p⟩
    rw [(identified _ _).mp h] at b e
    rw [read] at e
    have l : Binary.Loaded c source := by
      apply Eq.trans _ Port.contents
      unfold Binary.table
      apply congrArg List.ofFn
      funext i
      rw [a,b,show beginAt w.length=root w from rfl,topWord w]
    exact (Port.exactStop l e).mp p
  intro q
  exact ⟨_,sender w,header w,rfl,rfl,rfl,by rw [read];rfl,(stop w k t).mpr q⟩

theorem exactReader (w : Word) : reader (board w) ↔ Port.drains w := by
  rw [reader,←external w]
  exact exists_congr fun k => exists_congr fun t => (firstTime w k t).trans (stop w k t).symm

theorem coupled {w : Word} (a : Domain w) :
    Stripe.rings (board w) ↔ reader (board w) :=
  (exactAlarm a).trans (exactReader w).symm

end Rule30.ForwardLoom.Bobbin.Matrix
