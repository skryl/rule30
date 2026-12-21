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

namespace JoinLow

def front : List Tile :=
  [2,1,2,3,1,2,0,4,4,1,2,1,1,1,2,2,1,2,1,1,0,0,0,0,1,1,1]

def rear : List Tile :=
  [2,1,2,1,2,1,2,2,1,1,0,1,2,1,0,0,2,0,0,4,1,2,1,1,1,2,2,1,2,1,1,2,2,2,2,2,1,2,1,1,2,2,2,2,2,1,2,1,2,1,2,1,2,1,1,2]

def bit (b : Bool) := Switch.bit (!b)

def slots (b : Bool) := bit b ++ rear
def switch (b : Bool) := front ++ slots b

def middle : Fin 5 → Trace
  | 0 => digits "200202000122012212002021"
  | 1 => digits "200122012201"
  | 2 => digits "20012202021201212121202"
  | 3 => digits "2002122000202012220"
  | _ => digits "1222"

def costHead : Fin 5 → Nat
  | 0 => 42
  | 1 => 44
  | 2 => 41
  | 3 => 42
  | _ => 40

def sendTo : Bool → Fin 5 → Fin 5
  | false, 0 => 3
  | false, 1 => 2
  | false, 2 => 0
  | false, 3 => 1
  | false, _ => 2
  | true, 0 => 4
  | true, 1 => 3
  | true, 2 => 0
  | true, 3 => 1
  | true, _ => 2

def cost : Bool → Fin 5 → Nat
  | false, 0 => 132
  | false, 1 => 136
  | false, 2 => 134
  | false, 3 => 135
  | false, _ => 131
  | true, 0 => 135
  | true, 1 => 134
  | true, 2 => 134
  | true, 3 => 135
  | true, _ => 131

def costTail (b : Bool) (i : Fin 5) := cost b i - costHead i

theorem span_front : span front=720 := by rfl
theorem span_rear : span rear=1510 := by rfl
theorem span_switch (b : Bool) : span (switch b)=2264 := by cases b <;> rfl

end JoinLow

end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
