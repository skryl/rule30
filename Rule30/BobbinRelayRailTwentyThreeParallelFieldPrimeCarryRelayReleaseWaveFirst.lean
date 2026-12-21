import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseFirst
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseWaveOrbit

/-!
An external reader can recover the first strobe on a 48-tick grid on the periodic supply
fixed before assigning any inputs. Each candidate uses the same Initial.ray
and is high exactly until the weighted score is reached.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Wave
open Rule30.Pulse.Five (Formula)
variable {α : Type}

theorem firstStrobe (a : α → Bool) (u : Tally.Program α) (r : Formula α)
    (j : Nat) (l : j≤Tally.total a u) :
    let t := Initial.check u r j
    Rule30.run (board a u r) t (↑t-↑(Initial.ray u r+1:Nat))=decide (j<Tally.total a u) := by
  intro t
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst j
    rw [decide_eq_false (by omega),show (↑t:Int)-↑(Initial.ray u r+1:Nat)=Initial.site a u r-1 by
      change (↑(Initial.start a u r):Int)-↑(Initial.ray u r+1:Nat)=Initial.site a u r-1
      unfold Initial.site;omega]
    exact (strobe a u r).2.1
  rw [decide_eq_true e,board,sample]
  have h := before (n:=Initial.ray u r) (j:=Initial.base (Initial.program u r)/4+j)
    (launch a u r).1 (by unfold Initial.index;omega)
  rw [show date (Initial.base (Initial.program u r)/4+j)=2+t by unfold date t Initial.check;omega,steps_add] at h
  exact h

end Wave
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
