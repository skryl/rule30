import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeLatch
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionStream

/-!
Re-cut the 5,850-ray signed record immediately after its control
latch. The physical data field stays in place. In these coordinates
an arbitrary program can be terminated with another zero test.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store

def record (o : Flow.Op) (d : Bool) (s : Tape) :=
  tape Motion.forward (o.raw d (tape Motion.back (tape latch s)))

theorem commute (o : Flow.Op) (d : Bool) (j : Nat) (s : Tape) :
    hold j (record o d s)=record o d (hold j s) := by
  rw [hold,hold,record,record,Weight.waiting,o.commute,Weight.waiting,Weight.waiting]

theorem shift (o : Flow.Op) (d : Bool) (s : Tape) :
    tape latch (record o d s)=Motion.record o d (tape latch s) := by
  rw [Motion.record,Motion.entry,tape_append]
  rfl

theorem leave (hn : 2≤n) (h : Running x n i b)
    (d : drop x n=tape Motion.back (tape latch s)) :
    Weight.State x (n+444) (i+26) (label b) ∧ drop x (n+444)=s := by
  have p := (Motion.restore b).follow (Command.launch b)
  have e : drop (steps x (12*i)) n=
      tape Motion.back (tape latch (fillTrace (stack i) s)) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,d,Weight.waiting,Weight.waiting]
  obtain ⟨g,m⟩ := p.issue hn h.mark e
  refine ⟨⟨?_,?_⟩,p.after d⟩
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,show trace _ _ _=_ from p.through h.pulses e,
      Nat.add_comm i,←append_train]
  rw [Nat.mul_add,steps_add]
  exact m

theorem execute (o : Flow.Op) (d : Bool) (hn : 2≤n) (h : Weight.State x n i (label b))
    (f : drop x n=record o d s) :
    Weight.State x (n+5850) (i+333+(o.charge (b,d)).val) (label (o.next (b,d))) ∧
      drop x (n+5850)=s := by
  rw [record] at f
  have p := Motion.put b
  obtain ⟨g,m⟩ := Weight.cross p hn h f
  obtain ⟨v,w⟩ := o.issue (by omega) ⟨g,m⟩ (p.after f)
  rw [show n+5850=n+98+5308+444 by omega,
      show i+333+(o.charge (b,d)).val=i+5+302+(o.charge (b,d)).val+26 by omega]
  exact leave (by omega) v w

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
