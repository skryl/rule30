import Rule30.WatchHeadCanalUnisonPhaseBarrier

/-! One concrete collision for joint 11 and 13 phase checks.
Both tapes have a single Y and five X records, then one zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
open Fast (Clock)
namespace Phase

def positive : Word := [false,false,false,false,true,false]
def negative : Word := [true,false,false,false,false,false]
def gap : Nat := 33056565380087516467200

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem halted (k : Nat) : tape positive k=[] ↔ 77≤k :=
  ForwardLoom.Bobbin.Logic.first (input positive) (n:=76) (by decide +kernel)
    (by decide +kernel) k

theorem alive (k : Nat) : tape negative k≠[] := by
  let w := input negative
  have e : tapeAt bobbin w 75=tapeAt bobbin w 70 := by
    dsimp only [w]
    decide +kernel
  have h (n : Nat) : tapeAt bobbin w (5*(14+n))=tapeAt bobbin w 70 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.add_succ,tapeAt,ForwardLoom.Bobbin.five]
      change ForwardLoom.Bobbin.consume (tapeAt bobbin w (5*(14+n)))=_
      rw [ih]
      exact (ForwardLoom.Bobbin.five w 14).symm.trans e
  intro no
  have g := (recurrent bobbin w (k:=k) no (5*(14+k)-k)).1
  rw [Nat.add_sub_of_le (by omega),h] at g
  exact (show tapeAt bobbin (input negative) 70≠[] by decide +kernel) g

theorem sample (q : Clock) (p : q.P=256) (t : Nat) :
    movie (start (input positive) q).x t=
    movie (start (input negative) q).x (gap+t) := by
  have r : lag q positive=lag q negative+gap := by
    rw [lag,lag,p]
    decide +kernel
  funext i j
  rw [viewed,viewed,r,Nat.add_assoc (lag q negative)]

theorem clocks : gap%11=0 ∧ gap%13=0 ∧ gap%143=0 := by decide +kernel

end Phase
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
