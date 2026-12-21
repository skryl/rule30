import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeInstall

/-!
After consuming the nominal fee the remaining pulse count is
tested for zero. The next live control becomes available at the
same tick on every branch, in front of any subsequent program.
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

structure Signal (x : Tape) (n j : Nat) (b : Bool) (s : Tape) : Prop where
  mark : Mark x n (prolonged (!b))
  suffix : drop x n=hold j s

theorem equalize (hn : 2≤n) (h : Running x n (Flag.residue b) b)
    (d : drop x n=hold j (tape Flag.adapter s)) :
    Signal (steps x 720) (n+994) (j+60) b s := by
  have l : drop (steps x (12*Flag.residue b)) n=
      tape Flag.adapter (hold (j+Flag.residue b) s) := by
    rw [Repeat.before,show trace _ _ _=stack _ from h.pulses,d,←hold,total,hold,Weight.waiting,hold]
  obtain ⟨p,q⟩ := (Flag.balance b).issue hn h.mark l
  rw [show 720=12*Flag.residue b+12*(Flag.boost b+14) by cases b <;> rfl,steps_add]
  refine ⟨q,?_⟩
  rw [Repeat.before,show trace _ _ _=stack _ from p,(Flag.balance b).after l,←hold,total,
      Nat.add_assoc j,show Flag.residue b+(Flag.boost b+14)=60 by cases b <;> rfl]

theorem issue (hn : 2≤n) (h : Weight.State x n i a) (d : drop x n=hold j (stock j s)) :
    Signal (steps x (12*(origin j-j))) (n+width j) (origin j) (decide (i=0)) s := by
  obtain ⟨r,p⟩ := repair hn h d
  rw [show 12*(origin j-j)=1140+108*(95+j)+720 by unfold origin depth;omega,
      steps_add,width,←Nat.add_assoc]
  exact equalize (by omega) r p

theorem ready (hn : 2≤n) (h : Weight.State x n (k+i) a) (d : drop x n=hold j (stock (j+k) s)) :
    Signal (steps x (12*(origin (j+k)-j))) (n+width (j+k)) (origin (j+k)) (decide (i=0)) s := by
  have l : drop (steps x (12*k)) n=hold (j+k) (stock (j+k) s) := by
    rw [Repeat.before,show trace _ _ _=stack _ from h.pulses.split.1,d,←hold,total]
  have g := issue hn h.delay l
  rw [←steps_add,show 12*k+12*(origin (j+k)-(j+k))=12*(origin (j+k)-j) by
      unfold origin depth;omega] at g
  exact g

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
