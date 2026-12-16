import Rule30.QueueVetoGeneratedResult
import Rule30.WatchHeadCanalNeedleReject

/-! The veto changes the actual generated zero. It excludes
every low-head parse at that tick, and the physical alarm stays
off for the entire response window on the edited copy. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)

def edited := veto (run (encoding.row (input false n)) (date (count n)))
def view : Row := fun i => edited n (i+↑(date (count n)))

theorem switched :
    Rightmost (view n) ((sender false n).row (date (count n)))
      ((sender false n).tap (count n+1)) := by
  have h := (contact n).2.2.1
  have z := (contact n).2.2.2.1
  constructor
  · rw [view,h,edited,veto,if_pos rfl,z]
    decide
  intro i hi
  rw [view,edited,veto,if_neg (by omega),installed,Clock.row,
    show (sender false n).P=1 from rfl,Nat.one_mul]
  rfl

theorem suppressed (m j : Nat) (w : Word) :
    ¬Queue.Binary.parse (sender false n) m (view n) j (false::w)=true := by
  have a := (Queue.Binary.reaches (c:=sender false n) (p:=program)
    (w:=input false n) (k:=count n) rfl
    (fun i h => alive false n i (by omega))).2.1
  change _+time false n (count n)=age (count n) (current false n (count n)).tape at a
  rw [cost,generated] at a
  have k : (sender false n).E+date (count n)=
      age (count n) (false::List.replicate 299 false) := a
  exact Queue.Binary.noHead k (switched n) _ _

theorem disarmed (u : Nat) (l : u≤268) : ¬detector.fires (run (edited n) u) := by
  rw [edited,installed]
  exact vetoed _ u l

end Rule30.QueueVeto.Generated
