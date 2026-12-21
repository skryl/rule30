import Rule30.BobbinLogicTailPrimeFingerProgram

/-! A switch with a single differing ray after two common clock ticks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048

namespace JoinHigh

def front : List Tile :=
  [2,1,2,3,1,2,2,1,1,3,3,1,4,0,0,0,1,1,1,1,4,1,1,1,1,4,1,1,1,1,3,3]

def rear : List Tile :=
  [2,1,0,1,1,0,1,3,3,1,4,1,1,1,1,4,1,2,1,1,2,1,2,1,2,1,1,2]

def bit (b : Bool) := Switch.bit (!b)

def slots (b : Bool) := bit b ++ rear
def switch (b : Bool) := front ++ slots b

def middle : Fin 5 → Trace
  | 0 => digits "200121202001212121212120"
  | 1 => digits "20012202002"
  | 2 => digits "122212002"
  | 3 => digits "20012201220122202120121"
  | _ => digits "20020200122020202020122"

def costHead : Fin 5 → Nat
  | 0 => 55
  | 1 => 55
  | 2 => 52
  | 3 => 56
  | _ => 51

def sendTo : Bool → Fin 5 → Fin 5
  | false, 0 => 0
  | false, 1 => 2
  | false, 2 => 4
  | false, 3 => 1
  | false, _ => 3
  | true, 0 => 3
  | true, 1 => 2
  | true, 2 => 4
  | true, 3 => 3
  | true, _ => 1

def cost : Bool → Fin 5 → Nat
  | false, 0 => 102
  | false, 1 => 100
  | false, 2 => 100
  | false, 3 => 105
  | false, _ => 99
  | true, 0 => 103
  | true, 1 => 100
  | true, 2 => 100
  | true, 3 => 104
  | true, _ => 100

def costTail (b : Bool) (i : Fin 5) := cost b i - costHead i

theorem span_front : span front=944 := by rfl
theorem span_rear : span rear=772 := by rfl
theorem span_switch (b : Bool) : span (switch b)=1750 := by cases b <;> rfl

end JoinHigh

end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
