import Rule30.LampStopCarrier29FanChain

/-! A balanced 1008-ray operand. Pulse latency is 718 ticks for either value. -/
namespace Rule30.LampStop.Carrier29.Index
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

def base (b : Bool) : Nat :=
  if b then 0x2e75468465cea8d08cb9d51a11973aa34232e75468465c6007b39582f83672b05f06ce560be0d9cac17c1b39582f83672b05f07107ff239b1f89f47363f13e8e6c7e27d1cd8fc4fa39b1f89f9e0249bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a21cf8b6bc03238bc084ea2c8
  else 0x2e75468465cea8d08cb9d51a11973aa34232e75468465c6007b39582f83883ff91cd8fc4fcf0124de68f2784bcd1e4f0979a3c9e12f34793c25e68f277269fdb8642e9b4f6c85d369ed90ba6d3db2174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8

def tick (q : Carry) (x : Nat) : Nat :=
  (x ^^^ ((x <<< 1) ||| (x <<< 2) ||| (if q=hot then 3 else if q=warm then 1 else 0))) % 2^1008

def state (b : Bool) : Nat → Nat
  | 0 => base b
  | t+1 => tick (clock t) (state b t)

def plate (b : Bool) (t : Nat) := state b (t%29)

def train := (List.range 718).map fun r => clock (7+r)
def signal := train ++ pulse

def FieldAt (x : Row) (n : Nat) (b : Bool) (p : Nat) :=
  ∀i : Nat, i<1008 → x (-↑(n+i:Nat))=(plate b p).testBit i

def Fields (x : Row) (n p : Nat) : List Bool → Prop
  | [] => True
  | b::bs => FieldAt x n b p ∧ Fields x (n+1008) (p+7) bs

theorem cycle (b : Bool) : state b 29=base b := by cases b <;> decide +kernel

theorem tip (b : Bool) :
    ∀u : Fin 29, Growth.triple ((state b u.val).testBit 1006) ((state b u.val).testBit 1007)=
      clock (u.val+7) := by cases b <;> decide +kernel

theorem first (b : Bool) :
    ∀u : Fin 29, state b u.val % 2^65=phase b u.val % 2^65 := by cases b <;> decide +kernel

end Rule30.LampStop.Carrier29.Index
