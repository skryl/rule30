import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryAlarm

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
For arbitrary input counts, the word 111101 distinguishes the final pass.
These scans check each possible remainder and each quotient parity, with
no assumptions on the input trits after the certified labels.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

namespace Slots

def offset (b : Bool) (r : Nat) :=
  match b,r with
  | false,0 => 114
  | false,1 => 165
  | false,2 => 195
  | false,3 => 231
  | false,4 => 261
  | false,_ => 298
  | true,0 => 87
  | true,1 => 117
  | true,2 => 191
  | true,3 => 233
  | true,4 => 262
  | true,_ => 306

def input (r : Nat) (a : Trace) := (stack r).reverse ++ a
def pulse (a : Trace) := Check.scan 61 480 twice a.length (Horizon.encode a) 41
def left (a : Trace) := Check.scan 61 466 (twice >>> 14) a.length (Horizon.encode a) 27
def finalPart (r : Nat) :=
  Check.scan 61 480 twice (prolonged true).length (Horizon.encode (prolonged true))
    (12*r-31) true (offset true r-(12*r+168)+1)

theorem idle : pulse (stack 6).reverse false 240=true := by decide +kernel

theorem even : ∀r : Fin 6,
    left (input r.val (mid false)) true (offset false r.val+1)=true := by
  decide +kernel

theorem oddStart : ∀r : Fin 3,
    pulse (input r.val (pattern 3)) true (offset true r.val+1)=true := by
  decide +kernel

theorem oddEnd : ∀r : Fin 3,
    pulse (input (3+r.val) (pattern 3)) false (12*(3+r.val)+168)=true ∧
      finalPart (3+r.val)=true ∧ 12*(3+r.val)+168≤offset true (3+r.val) := by
  decide +kernel

theorem small : ∀b,∀r : Fin 6,87≤offset b r.val ∧ offset b r.val≤306 := by
  decide +kernel

theorem distinct : ∀a b,∀r s : Fin 6,offset a r.val=offset b s.val → a=b ∧ r=s := by
  decide +kernel

end Slots

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
