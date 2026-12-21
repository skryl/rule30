import Rule30.LampStopCarrier29PairRun

/-! One passive 763-ray switch changes the marker without changing the lag. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048


namespace Twist

def start := 0x173aa34232e75468465cea8d08cb9d51a11973aa34232e3003d9cac17c1b39582f83672b05f06ce560be0e20ffe47363f13f3c049379a3c9dc9a7f6e190ba6d3db2174da7b642e9b4f6c85d373385a4a206f65a21cf8b6bc03238bc084ea2c8

def tick (q : Carry) (x : Nat) :=
  (x ^^^ ((x <<< 1) ||| (x <<< 2) ||| (if q=hot then 3 else if q=warm then 1 else 0))) % 2^763

def phase : Nat → Nat
  | 0 => start
  | p+1 => tick (clock p) (phase p)

def word (p : Nat) := phase (p%29)

def Slot (x : Row) (n p : Nat) :=
  ∀j : Nat,j<763 → x (-↑(n+j:Nat))=(word p).testBit j

def report (b : Bool) := (List.range 573).map (fun r => clock (7+r)) ++ flag (!b)

theorem cycle : phase 29=start := by decide +kernel

theorem tip : ∀u : Fin 29,
    Growth.triple ((phase u.val).testBit 761) ((phase u.val).testBit 762)=
      clock (u.val+7) := by decide +kernel

end Twist

end Rule30.LampStop.Carrier29.Pair
