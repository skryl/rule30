import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorRun

/-!
Before each visit to a fixed station, one record consumes 27 pulses.
The bit transported across the record is the NOR result of that step.
In particular the count selects a prefix of the operation stream.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y a : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Nor

structure Waiting (x : Tape) (n k : Nat) (b : Bool) (a : Tape) (i : Nat) : Prop where
  pulses : Distance x n k
  live : Mark (steps x (12*k)) n (prolonged (!b))
  data : drop x n=stream a i

theorem Waiting.ready (h : Waiting x n k b a i) :
    Ready (steps x (12*k)) n b a i := by
  refine ⟨h.live,?_⟩
  rw [Repeat.before,show trace _ _ _=stack k from h.pulses,h.data,unchanged]

theorem Waiting.pass (hn : 2≤n) (h : Waiting x n k b a i) :
    Waiting x (n+1092) (k+64) (nextBit b (a i)) a (i+1) := by
  have p := period b (a i)
  have d := h.ready.data.trans (advance a i)
  obtain ⟨v,c⟩ := p.issue hn h.live d
  have g := p.through h.pulses d
  refine ⟨?_,?_,p.after (h.data.trans (advance a i))⟩
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*k),Profile.join,reverse_cancel,
      show trace _ _ _=_ from v,show trace _ _ _=_ from g,Nat.add_comm k 64,append_train]
  rw [Nat.mul_add,steps_add]
  exact c

theorem Waiting.many (hn : 2≤n) (h : Waiting x n k b a i) (j : Nat) :
    Waiting x (n+1092*j) (k+64*j) (acc a i b j) a (i+j) := by
  induction j with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,acc] using h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ,acc,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact Waiting.pass (by omega) ih

theorem Waiting.consume (h : Waiting x n (k+l) b a i) :
    Waiting (steps x (12*k)) n l b a i := by
  refine ⟨h.pulses.split.2,?_,?_⟩
  · rw [←steps_add,←Nat.mul_add]
    exact h.live
  rw [Repeat.before,show trace _ _ _=stack k from h.pulses.split.1,h.data,unchanged]

def tick (k : Nat) := 1092*(k/27)+12*(k%27)
def ray (n k : Nat) := n+1092*(k/27)

theorem Waiting.arrive (hn : 2≤n) (h : Waiting x n k b a i) :
    Ready (steps x (tick k)) (ray n k) (acc a i b (k/27)) a (i+k/27) := by
  have f := Waiting.many hn h (k/27)
  rw [show k+64*(k/27)=91*(k/27)+k%27 by omega] at f
  have e := f.consume.ready
  rw [←steps_add,show 12*(91*(k/27))=1092*(k/27) by omega] at e
  exact e

end Nor

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
