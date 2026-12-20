import Rule30.BobbinLogicTailPrimeCheck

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

namespace Switch

def front : List Tile :=
  [2,1,2,3,1,2,2,1,1,3,3,1,4,1,1,1,1,4,1,1,1,1,1,1,1,0,0,0,0,0,0,1,1,1,1,1,0,0,1,1]

def rear : List Tile :=
  [2,1,2,1,1,0,1,1,4,1,2,1,1,2,1,2,1,2,1,1,2]

def bit : Bool → List Tile
  | false => [2]
  | true => [0,1]

def slots (b : Bool) := bit b ++ rear
def switch (b : Bool) := front ++ slots b

def middle : Fin 5 → Trace
  | 0 => digits "212012200122012221"
  | 1 => digits "200212200122012202"
  | 2 => digits "20020200012201221212202"
  | 3 => digits "2002122000202012220"
  | _ => digits "1222121221202"

def costHead : Fin 5 → Nat
  | 0 => 58
  | 1 => 56
  | 2 => 53
  | 3 => 58
  | _ => 51

def sendTo : Bool → Fin 5 → Fin 5
  | false, 0 => 3
  | false, 1 => 0
  | false, 2 => 4
  | false, 3 => 2
  | false, _ => 1
  | true, 0 => 4
  | true, 1 => 0
  | true, 2 => 3
  | true, 3 => 2
  | true, _ => 1

def cost : Bool → Fin 5 → Nat
  | false, 0 => 92
  | false, 1 => 90
  | false, 2 => 89
  | false, 3 => 93
  | false, _ => 86
  | true, 0 => 94
  | true, 1 => 90
  | true, 2 => 88
  | true, 3 => 93
  | true, _ => 86

def costTail (b : Bool) (i : Fin 5) := cost b i - costHead i

theorem span_front : span front=976 := by rfl
theorem span_rear : span rear=554 := by rfl
theorem span_switch (b : Bool) : span (switch b)=1564 := by cases b <;> rfl

end Switch

end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
