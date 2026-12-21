import Rule30.LampStopCarrier29RimQuarterDuetBridgeRingsTrace

/-! An unscaled Q-compatible AND. During each quiet round the
645 rays return to the same state. On departure the first 59 provide
the certified input to the gate. At tick 43 its output is ray 62.
The unedited continuation and both one-bit diagnostics are checked
against the same outgoing clock and the two opposite pair flags. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot

def plate (b : Bool) : Nat := if b then
  0x8e6c7e27d1cd8fc4fa39b1f89f47363f13e8e6c7e27e780926f34793c25e68f2784bcd1e4f0979a3c9e12f34793b934fedc32174dcce1692881bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8
  else 0x8e6c7e27d1cd8fc4fa39b1f89f47363f13e8e6c7e27e780926f34793c25e68f2784bcd1e4f0979a3c9e12f34793b934fedc32174dcce1692881bd968b4a37b2d16946f65a21cf8b6bc03238bc084ea2c8

def edge (b : Bool) := plate b >>> 59
def front := Pick.digits "00121202021212121212122012200001212020202020212201212220201222121221200121202020202020021221200"
def pre := front.take 43
def post := front.drop 43
def state (b : Bool) := advance pre (edge b)
def changed (b e : Bool) := state b ^^^ (if e then 8 else 0)
def lead := Rearm.carrier 48 445

theorem quiet (b : Bool) :
    advance beat29 (plate b)%2^645=plate b ∧
    emit 645 beat29 (plate b)=Rearm.carrier 5 29 := by
  cases b <;> decide +kernel

theorem face (b : Bool) : emit 586 pre (edge b)=Rearm.carrier 5 43 ∧
    (state b).testBit 3=b := by cases b <;> decide +kernel

theorem origin (b : Bool) (i : Fin 65) : (plate b).testBit i.val=(Carrier29.start (!b)).testBit i.val := by
  revert i
  cases b <;> decide +kernel

def pathA : List Field.Pair.Prime.Cut := [
    (7, Pick.digits "12121220021220202020020202021201212012212012122121212200212212"),
    (12, Pick.digits "22020212122201220202020201220122001220212121212012202020212012121212202"),
    (12, Pick.digits "20202121212002122001212002020202122220212122120021222212012121202020122212122000"),
    (12, Pick.digits "120202122120021222020212012121202002122121212120021221201222012200020201222220212122202120")]

theorem initial (b : Bool) :
    Field.Pair.Prime.parts (stage 2) front pathA 59 (plate b)=true := by
  cases b <;> decide +kernel

end Adjust.Quarter.Duet.Bridge.Rings.Pilot
end Rule30.LampStop.Carrier29.Rim
