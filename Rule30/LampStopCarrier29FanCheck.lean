import Rule30.LampStopCarrier29Write

/-! All sixteen Boolean functions in six consecutive rays and eight consecutive ticks. -/
namespace Rule30.LampStop.Carrier29.Fan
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

def front := digits "001212020212121212121220122000012120202020202122012"
def cuts : List Field.Pair.Prime.Cut := [
  (12,digits "2212002122002122"),
  (12,digits "22202002020122012120122020"),
  (12,digits "020212221212201220122000202122220122")]

theorem entry (b : Bool) : Field.Pair.Prime.parts pulse front cuts 59 (start b)=true := by
  cases b <;> decide +kernel

def edge (b : Bool) : Nat → Nat
  | 0 => start b / 2^59
  | t+1 => rawTick ((front[t]?).getD cold) (edge b t)

abbrev Op := Fin 16

def gate (op : Op) (fire b : Bool) := op.val.testBit (fire.toNat+2*b.toNat)

def probe (op : Op) : Nat × Nat :=
  match op.val with
  | 0 => (43,64)
  | 1 => (46,63)
  | 2 => (43,62)
  | 3 => (45,62)
  | 4 => (47,61)
  | 5 => (44,60)
  | 6 => (43,60)
  | 7 => (48,60)
  | 8 => (43,61)
  | 9 => (45,59)
  | 10 => (45,60)
  | 11 => (49,63)
  | 12 => (44,62)
  | 13 => (50,61)
  | 14 => (49,61)
  | _ => (43,63)

def age (op : Op) := (probe op).1
def pos (op : Op) := (probe op).2

theorem bounds : ∀op : Op, 43≤age op ∧ age op≤50 ∧ 59≤pos op ∧ pos op≤64 := by
  decide +kernel

theorem facts : ∀(op : Op) (b : Bool),
    (edge b (age op)).testBit (pos op-59)=gate op true b ∧
    (edge b (age op-29)).testBit (pos op-59)=gate op false b ∧
    (word b (age op)).testBit (pos op)=gate op false b := by
  decide +kernel

end Rule30.LampStop.Carrier29.Fan
