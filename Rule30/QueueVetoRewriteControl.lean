import Rule30.QueueVetoRewriteResult

/-! The diagnostic changes exactly the current low-head tap.
It removes all parses with the original head and gives an
all-time negative from the edited copy. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Generated (veto detector)

variable (n : Nat)

def edited := veto (run (encoding.row (input false n)) (date n))
def view : Row := fun i => edited n (i+↑(date n))

theorem switched :
    Rightmost (view n) ((sender n false).row (ticks n))
      ((sender n false).tap (rank n)) := by
  have a := raw n false
  constructor
  · rw [view,a.1,edited,veto,if_pos rfl,a.2]
    decide
  intro i hi
  rw [view,edited,veto,if_neg (by omega),installed,Clock.row,
    show (sender n false).P=2 from rfl,senderRow,frame,←date]

theorem suppressed (m j : Nat) (w : Word) :
    ¬Queue.Binary.parse (sender n false) m (view n) j (false::w)=true := by
  have a := (Queue.Binary.reaches (c:=sender n false) (p:=program)
    (w:=input false n) (k:=count n) rfl
    (fun i h => alive false n i (by omega))).2.1
  change _+time false n (count n)=age (count n) (current false n (count n)).tape at a
  rw [cost,generated] at a
  have k : (sender n false).E+ticks n=age (count n) (false::(payload n).tail) := a
  exact Queue.Binary.noHead k (switched n) _ _

theorem disarmed (u : Nat) : ¬detector.fires (run (edited n) u) := by
  rw [edited,installed]
  exact vetoed n u

end Rule30.QueueVeto.Rewrite
