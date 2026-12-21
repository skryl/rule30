import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagBalance
import Rule30.BobbinLogicTailPrimeWeightReset
import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
Destructively read a nonnegative counter in units of five pulses.
The first reset and test distinguish zero from every positive input.
Two further copies keep the result and align the duration to Q.
The following literal tape is available on the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Flag
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i : Nat} {a : Fin 5} {b : Bool}

def phase (s : Tape) := Weight.reset (Weight.Six.load s)
def exitTape (s : Tape) := tape Weight.Six.back (reserve 5 s)
def sensor (s : Tape) := phase (phase (phase (exitTape s)))

def code (b : Bool) : Fin 5 := if b then 3 else 1
abbrev Snapshot (x : Tape) (n : Nat) (b : Bool) := Weight.State x n (residue b) (code b)

theorem first (hn : 2≤n) (h : Weight.State x n (5*i) a) (d : drop x n=phase s) :
    Snapshot (steps x 316) (n+456) (decide (i=0)) ∧ drop (steps x 316) (n+456)=s := by
  obtain ⟨p,q⟩ := Weight.restart hn h d
  rw [show 316=132+184 by rfl,steps_add,show n+456=n+192+264 by omega]
  by_cases z : i=0
  · subst i
    exact Weight.Six.step (i:=0) (by omega) p q
  rw [decide_eq_false z]
  by_cases u : i=1
  · subst i
    exact Weight.Six.step (i:=5) (by omega) p q
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (show 6≤5*i by omega)
  rw [r] at p
  exact Weight.Six.saturated (by omega) p q

theorem keep (hn : 2≤n) (h : Snapshot x n b) (d : drop x n=phase s) :
    Snapshot (steps x 316) (n+456) b ∧ drop (steps x 316) (n+456)=s := by
  cases b
  · exact first (i:=1) hn h d
  exact first (i:=0) hn h d

theorem convert (b : Bool) :
    Trio.Panel (pattern (code b)) (register b) (tape Weight.Six.back) 90 5 := by
  cases b
  · exact Weight.Six.end_ok 5
  exact Weight.Six.end_ok 0

theorem test (hn : 2≤n) (h : Weight.State x n (5*i) a) (d : drop x n=sensor s) :
    let b := decide (i=0)
    Running (steps x 1008) (n+1458) (residue b) b ∧ drop (steps x 1008) (n+1458)=s := by
  obtain ⟨p,q⟩ := first hn h d
  obtain ⟨r,t⟩ := keep (by omega) p q
  obtain ⟨v,w⟩ := keep (by omega) r t
  obtain ⟨g,y,z⟩ := Weight.Six.carry (convert (decide (i=0))) (by omega) v.pulses v.marker w
  rw [show 1008=316+316+316+12*5 by rfl,steps_add,steps_add,steps_add,
    show n+1458=n+456+456+456+90 by omega]
  exact ⟨⟨g,y⟩,z⟩

end Field.Pair.Prime.SixPulse.Command.Flag
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
