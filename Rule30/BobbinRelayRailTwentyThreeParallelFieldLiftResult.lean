import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftPrune
import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftReturn
import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftPassive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All-period obstruction. A fixed finite field returning the unchanged Q history at arbitrarily large inverse depths is already passive at one period, even with arbitrary internal clock phases.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

open Proof

theorem verified : book.Valid := by
  exact ⟨cleanStart,allnotAllowed,backStart,allimpliesBack,frontStart,allimpliesFront⟩

variable {x s t : Tape} {n d w : Nat} {c : Bool} {f : Nat → Machine.Registers}

theorem noLift (h : Returns x n) : ∀i≤n,Cycle (ray x i) 12 :=
  Book.noLift verified x n (boundary h)

theorem unchanged (h : Returns x n) (k : Nat) :
    ∀i<n, reserve k x i=x i := fixed book verified h k

theorem transparent (h : Returns x n) (k : Nat) (s : Tape) :
    reserve k (Rec.concat x n s)=Rec.concat x n (reserve k s) :=
  attach book verified h k s

theorem stable (h : Returns x n) (q : Stable s) : Stable (Rec.concat x n s) := by
  have e : reserve 1 s=s := q
  change reserve 1 (Rec.concat x n s)=_
  rw [transparent h,e]

theorem translation (h : Returns x n) (q : Stable s)
    (g : Machine.Fixed.Port (Rec.concat x n s) t d w c f) (i : Nat) :
    (f i).pulses=(f 0).pulses+i ∧ (f i).data=(f 0).data :=
  Machine.Fixed.translation (stable h q) g i

theorem noTest (h : Returns x n) (q : Stable s)
    (e : (f 0).data≠(f 1).data ∨ (f 0).pulses=(f 1).pulses) :
    ¬Machine.Fixed.Port (Rec.concat x n s) t d w c f :=
  Machine.Fixed.noTest (stable h q) e

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
