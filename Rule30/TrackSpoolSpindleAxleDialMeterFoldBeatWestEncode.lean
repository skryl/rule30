import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestWide

/-!
Two fifteen-pulse exits. Both save the accumulator. A choice of
four pulse bits allows a second copy on the neighboring channel.
No condition is put on the seven sites past the primary register.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Plan.Packed (join)
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

def route (a : Bool) :=
  Register.pulses (if a then "122313200331001" else "122312210231201")

def packet (a : Bool) (q : Nat) := (route a).foldl broad (Plan.Packed.join 1 14 0 q)
def upper (a : Bool) (q : Nat) := packet a q >>> 14

theorem width : ∀a,(route a).length=15 := by decide +kernel

theorem status : ∀a,∀q:Fin 256,
    packet a q.val=Plan.Packed.join 1 14 0x5b2 (upper a q.val) ∧
    (upper a q.val).testBit 0=q.val.testBit 0 ∧
    (forward (upper a q.val) 8).testBit 7=(q.val.testBit 0 && a) := by
  decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
