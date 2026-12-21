import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionBridge
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowLiteral

/-!
Supply a stream of independently programmed signed arithmetic operations.
A 338-ray entry exposes the old control at one cell. A 204-ray exit
makes the new control available to the next entry on the same orbit.
Every suffix is invariant under an arbitrary number of Q pulses.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Trio.Logic.Store

abbrev Code := Nat → Flow.Op

def record (o : Flow.Op) (b : Bool) (s : Tape) := tape entry (o.raw b (tape back s))

theorem span_entry : span entry=338 := by rfl
theorem span_back : span back=204 := by rfl

theorem size (o : Flow.Op) (b : Bool) : Prefix (record o b) 5850 :=
  (Flag.tiles entry).thenDo ((o.size b).thenDo (Flag.tiles back))

theorem steady (o : Flow.Op) (b : Bool) (s : Tape) (k : Nat) :
    fillTrace (stack k) (record o b s)=record o b (fillTrace (stack k) s) := by
  rw [record,record,Weight.waiting,o.commute,Weight.waiting]

def stream (f : Code) (a : Tape) (j : Nat) : Tape :=
  fun t => record (f (j+t/5850)) (a (j+t/5850)) Switch.zero (t%5850)

theorem advance (f : Code) (a : Tape) (j : Nat) :
    stream f a j=record (f j) (a j) (stream f a (j+1)) := by
  funext t
  by_cases h : t<5850
  · rw [stream,Nat.div_eq_of_lt h,Nat.add_zero,Nat.mod_eq_of_lt h]
    exact (size _ _).same _ _ _ h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 5850≤t by omega)
  refine Eq.trans ?_ (congrFun ((size (f j) (a j)).endAt (stream f a (j+1))) r).symm
  rw [stream,stream,show j+(5850+r)/5850=j+1+r/5850 by omega,
    show (5850+r)%5850=r%5850 by omega]

theorem unchanged (f : Code) (a : Tape) (j k : Nat) :
    fillTrace (stack k) (stream f a j)=stream f a j := by
  funext t
  induction t using Nat.strongRecOn generalizing j with
  | ind t ih =>
    rw [advance f a j,steady]
    by_cases h : t<5850
    · exact (size _ _).same _ _ _ h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 5850≤t by omega)
    change drop (record _ _ _) 5850 r=drop (record _ _ _) 5850 r
    rw [(size _ _).endAt,(size _ _).endAt]
    exact ih r (by omega) (j+1)

def exitTape (f : Code) (a : Tape) (j : Nat) := tape back (stream f a (j+1))
def action (f : Code) (a : Tape) (j : Nat) := (f j).raw (a j) (exitTape f a j)

theorem split (f : Code) (a : Tape) (j : Nat) :
    stream f a j=tape entry (action f a j) := advance _ _ _

theorem latchAt (f : Code) (a : Tape) (j : Nat) :
    stream f a j=tape latch (tape forward (action f a j)) := by
  rw [split,entry,tape_append]

theorem exitStable (f : Code) (a : Tape) (j k : Nat) :
    fillTrace (stack k) (exitTape f a j)=exitTape f a j := by
  rw [exitTape,Weight.waiting,unchanged]

theorem actionStable (f : Code) (a : Tape) (j k : Nat) :
    fillTrace (stack k) (action f a j)=action f a j := by
  rw [action,Flow.Op.commute,exitStable]

theorem prepared (f : Code) (a : Tape) (j : Nat) :
    action f a j=(f j).raw (a j) (reserve 303 (exitTape f a j)) := by
  have h : reserve 303 (exitTape f a j)=exitTape f a j :=
    (congrArg (reserve 303) (exitStable f a j 303).symm).trans (Repeat.unpacked _ _)
  rw [h]
  rfl

end Field.Pair.Prime.SixPulse.Command.Motion
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
