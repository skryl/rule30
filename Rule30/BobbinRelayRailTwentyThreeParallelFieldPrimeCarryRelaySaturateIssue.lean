import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateInstall

/-!
After removing any nominal fee, classify the entire remaining count
and transmit it as a physical marker in front of any continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

variable (f : Nat → Bool)

theorem launch (hn : 2≤n) (h : Weight.State x n (k+i) (label b))
    (l : drop x n=Cascade.hold j (tape clear s)) :
    Running (steps x (12*(k+10))) (n+180) i false ∧
      drop (steps x (12*(k+10))) (n+180)=Cascade.hold (j+k+10) s := by
  rw [Cascade.hold,Weight.waiting,←Cascade.hold] at l
  have u := Weight.cross (clear_ok b) hn h l
  rw [show k+i+10=k+10+i by omega] at u
  have v : Running x (n+180) (k+10+i) false := ⟨u.1,u.2⟩
  refine ⟨v.delay,?_⟩
  rw [Repeat.before,show trace _ _ _=stack _ from v.pulses.split.1,(clear_ok b).after l,
    ←Cascade.hold,Cascade.total,Nat.add_assoc]

/-- The previous control may finish in either state. The new control is
    chosen by the generated score, with one common arrival time and tape. -/
theorem ready (hn : 2≤n) (h : Weight.State x n (k+i) (label b))
    (l : drop x n=Cascade.hold j (stock f (j+k) s)) :
    Cascade.Signal (steps x (12*(origin (j+k)-j))) (n+space (j+k)) (origin (j+k))
      (f (min i 12)) s := by
  obtain ⟨a,p⟩ := launch hn h l
  obtain ⟨u,v⟩ := repair f (by omega) a p
  have g := equalize (by omega) u v
  have e : (bit f i ^^ f 0)=f (min i 12) := by
    rw [bit,Table.normalized];cases f (min i 12) <;> cases f 0 <;> rfl
  rw [e,←steps_add,←steps_add,show 12*(k+10)+((6780+12*(3*(565+(j+k+10))+3))+240)=
      12*(origin (j+k)-j) by unfold origin depth;omega,
    show n+180+9992+(60*(565+(j+k+10))+56)+336=n+space (j+k) by unfold space cover;omega] at g
  exact g

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
