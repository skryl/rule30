import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanRestart

/-! A programmable transition of the live marker. The
command bit selects either the existing complement plate or a
new equal-duration plate that writes a low marker. Both take the
same amount of space and accept arbitrary old lag. -/
namespace Rule30.LampStop.Carrier29.Rim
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
set_option maxRecDepth 99000
set_option maxHeartbeats 550000000
set_option exponentiation.threshold 12000

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Logic

def output (a b : Bool) := !a && b

def plate (b : Bool) : Nat :=
  if b then Pair.Twist.start
  else 0x173aa34232e75468465cea8d08cb9d51a11973aa34232e3003d9cac17c1c41ffc8e6c7e27e780926f34793c25e68f2784bcd1e4f0979a3c9dc9a7f6e190ba6e670b49440decb4439f16d780647178b60c8e2f16c191c5e2d83238bc084ea2c8

def marked (b : Bool) := Rearm.carrier 7 573 ++ Pair.flag b

def tail : Nat := 0x173aa34232e75468465cea8d08cb9d51a11973aa34232e3003d9cac17c1b39582f83672b05f07107ff239b1f89f47363f13e8e6c7e27e780926f34793c25e68f2784bcd1e4f0979a3c9dc9a7f6e190ba6d3db2174da7b642e9b4f6c85d373385a4a206f65a21cf8b6bc03238bc084ea2c8
def age (b : Bool) := 631+29*b.toNat
def paid (b : Bool) := Rearm.carrier 7 (age b) ++ pulse

theorem pass (b : Bool) : Pass (plate b) 763 0 7 := by
  cases b <;> constructor <;> decide +kernel

theorem settle : Pass tail 903 0 7 := by
  constructor <;> decide +kernel

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Logic
end Rule30.LampStop.Carrier29.Rim
