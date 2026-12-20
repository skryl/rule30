import Rule30.HiddenFollowRefire

/-!
Two literal control sites and a periodic segment.
The first phase encodes A. The second phase encodes either AND
or OR of A with the separate stored site B. The two inputs
are independent and the remaining eastern cells stay fixed.
-/
namespace Rule30.HiddenFollow.Loop.Refire
open HiddenTile HiddenTile.Relay

inductive Gate where | both | either | pivot
  deriving DecidableEq

namespace Gate

def width : Gate → Nat
  | pivot => 168
  | _ => 194

def origin (g : Gate) : Int := -78-↑g.width

def input : Gate → Nat
  | both => 101
  | either => 127
  | pivot => 113

def base : Gate → Nat
  | pivot => 0x9e2bc54b884630e213dee0b4d471b9d6b26e75ac9b
  | both => 0x278af1b9d6bc543884632ead3dee0b4d471b9d6b26e75ac9b
  | either => 0x10daf150e213dee0b4f7b294fd2ca53f471b9d6b26e75ac9b

def result (g : Gate) (a b : Bool) :=
  match g with
  | both => a && b
  | either | pivot => a || b

def start : Gate → Nat
  | both => 256
  | either => 239
  | pivot => 222

def second (g : Gate) (a b : Bool) := g.start+17*(g.result a b).toNat

def leading (a : Bool) := Cascade.change 0x16d59d6326e75ac9b9d6b26e75ac9b 91 a

def body (g : Gate) (b : Bool) := Cascade.change g.base g.input b

def seed (g : Gate) (a b : Bool) := 2^g.width*leading a+g.body b

def index : Gate → Bool → Bool → Nat
  | both, false, false => 52
  | both, false, true => 16
  | both, true, false => 164
  | both, true, true => 16
  | either, false, false => 58
  | either, false, true => 2
  | either, true, false => 12
  | either, true, true => 9
  | pivot, false, false => 69
  | pivot, false, true => 9
  | pivot, true, false => 73
  | pivot, true, true => 9

theorem first_check : ∀ a, accepts (leading a) (arrival a) (if a then 33 else 56)=true := by
  decide +kernel

theorem fit : ∀ g b, body g b<2^g.width ∧ g.input<g.width := by
  intro g;cases g <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem second_check : ∀ g a b, accepts (seed g a b) (g.second a b) (g.index a b)=true := by
  intro g;cases g <;> decide +kernel

end Gate
end Rule30.HiddenFollow.Loop.Refire
