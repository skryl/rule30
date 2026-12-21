import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTallyCapLayout
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCappedTable

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The first trigger advances by 168 ticks per unit of excess. At that trigger
there are sixteen simultaneous output bits representing all Boolean maps
of the two low bits of the negated excess modulo four.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

namespace Quota
open Rotor
open Rotor.Cap (drive detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

variable {a : α → Bool} {u : Program α}

theorem excess (h : m≤total a u) :
    index a u m+(total a u-m)=4*epochs u m+8 := by
  have g := value_eq a u
  have r := exactIndex a u m
  unfold limit at r
  omega

theorem timing (h : m≤total a u) :
    clock a u m+48+168*(total a u-m)=stop u m := by
  have r := excess h
  unfold clock Terminal.date stop Capped.stop
  omega

theorem payload (h : m≤total a u) (f : Fin 16) :
    Rule30.run (board a u m) (clock a u m) (Capped.site f)=
      f.val.testBit ((4-(total a u-m)%4)%4) := by
  have r := excess h
  have e : index a u m%4=(4-(total a u-m)%4)%4 := by omega
  rw [←e]
  exact Capped.payload (armed a u m) ((early a u m).mpr h) f

end Quota

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
