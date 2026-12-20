import Rule30.LampStopCarrier29Write

/-! Two clock receivers. The two phases in each case have one common prefix before their respective output marker. -/
namespace Rule30.LampStop.Carrier29.Rearm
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

def carrier (p t : Nat) := (List.range t).map fun r => clock (p+r)
def incoming (positive : Bool) := if positive then carrier 0 29 else pulse

/-- False keeps the positive test. True inverts it. -/
def value (invert positive : Bool) := invert ^^ positive
def cut (d : Bool) := if d then 164 else 330
def rest (d : Bool) := if d then 422 else 621
def split (d : Bool) := if d then 115 else 251
def delay (d : Bool) := if d then 287 else 436
def entry (d : Bool) := if d then 1 else 5
def origin (d : Bool) := if d then 3 else 28
def width (d : Bool) := cut d + rest d
def cost (d : Bool) := split d + delay d
def before (d : Bool) := carrier (entry d) (split d)
def waiting (d : Bool) := carrier (origin d) (delay d)

def mid0 (h : Bool) :=
  if h then digits "012200001212"
  else digits "2212"
def mid1 (h : Bool) :=
  if h then digits "0001212020212121212121220"
  else digits "1220212212120202"

def head (d : Bool) : Nat := if d then 0x647178b60c8e2f16c191c5e2d83238bc084ea2c8 else 0x11cd8fc4fcf0124de68f277269fdb8642e9b99c2d251037b2d10e7c5b5e0191c5e2d83238bc084ea2c8
def tail (d : Bool) : Nat := if d then 0x190ba6d3db2174da7b642e9b4f6c85d369ed90ba6e670b49440decb45a51bd968b4a37b2d10e7c5b5e0191c5e2d83238bc084ea28a else 0xa72b4ec014e569d8029cad3b005395a7600a72b9299aa79ffeb9acdad0ab4e49310c68c5eb1736e1debe94dc3bd7d29b877afa5370ef5f4a6e1de8307531d9a33e5312d867ca625b0cf94cdb6
def mid (d h : Bool) := if d then mid1 h else mid0 h
def bridge (d h : Bool) := before d ++ mid d h
def final (d h : Bool) := carrier (origin d) (delay d+29*(value d h).toNat) ++ pulse

end Rule30.LampStop.Carrier29.Rearm
