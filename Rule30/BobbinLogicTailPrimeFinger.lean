import Rule30.BobbinLogicTailPrimeSwitch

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

namespace Finger

def front : List Tile :=
  [2,1,2,3,1,2,0,4,4,1,2,1,1,1,2,2,1,2,1,1,0,0,0,0,1,1,1]

def rear : List Tile :=
  [2,1,1,2,2,2,1,2,1,2,1,1,0,1,1,4,1,2,1,1,2,1,2,1,2,1,1,2]

def bit (b : Bool) := Switch.bit (!b)

def slots (b : Bool) := bit b ++ rear
def switch (b : Bool) := front ++ slots b

def middle : Fin 5 → Trace
  | 0 => digits "2002020001220"
  | 1 => digits "2001220122012201"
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
  | false, 0 => 0
  | false, 1 => 1
  | false, 2 => 3
  | false, 3 => 2
  | false, _ => 4
  | true, 0 => 1
  | true, 1 => 0
  | true, 2 => 3
  | true, 3 => 2
  | true, _ => 4

def cost : Bool → Fin 5 → Nat
  | false, 0 => 87
  | false, 1 => 91
  | false, 2 => 89
  | false, 3 => 89
  | false, _ => 86
  | true, 0 => 89
  | true, 1 => 89
  | true, 2 => 89
  | true, 3 => 89
  | true, _ => 86

def costTail (b : Bool) (i : Fin 5) := cost b i - costHead i

theorem span_front : span front=720 := by rfl
theorem span_rear : span rear=750 := by rfl
theorem span_switch (b : Bool) : span (switch b)=1504 := by cases b <;> rfl

def update : Bool → Fin 5 → Fin 5
  | false, 0 => 1
  | false, 1 => 2
  | false, 2 => 4
  | false, 3 => 0
  | false, _ => 3
  | true, 0 => 1
  | true, 1 => 2
  | true, 2 => 4
  | true, 3 => 3
  | true, _ => 0

def result : List Bool → Fin 5 → Fin 5
  | [], i => i
  | b::w, i => result w (update b i)

theorem result_append (u v : List Bool) (i : Fin 5) :
    result (u++v) i=result v (result u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih => exact ih (update b i)

end Finger

end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
