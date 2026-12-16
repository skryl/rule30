import Rule30.CompassBellApertureSevenSoundPortRivetAbacusEarly
import Rule30.CanalBallotTrainVeto

/-! Both unequal Tally inputs reach the same extended train
window four stations downstream. A separate comparison perturbs
one cell of the undisturbed medium at a display. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Ballot
open Plan.Packed (join)

def field : Nat := 0x9fb41f95a6f04b107a5d0c7cdc45e2cb43a3761b3
def sourceWord (p : Tally.Data) := join 1 164 field (Tally.lane p)
def changed : Nat :=
  0x18f9b88bc5968746ec367964b51329c79fcadef734703d2108eb4c22f9ce94bb3b07397bc4e4c4e784379fb79c67287048735cf64c7e4eb389fb41f95a6f04b107a5d0c7cdc45e2cb43a3761b3

def Builds (z : Nat) := Gate.toward 545 12 z (Gate.advance 545 12 z)=true ∧
    Gate.advance 545 12 z%2^72=Train.word

set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

theorem sourceBits : ∀i : Fin 164,field.testBit i.val=ground 8 (163-i.val) := by
  decide +kernel

theorem editedBits : ∀i : Fin 617,
    changed.testBit i.val=(ground 6 (778-i.val) ^^ decide (i.val=172)) := by
  decide +kernel

theorem buildLeft : Builds (sourceWord (true,false)) := by unfold Builds;decide +kernel
theorem buildRight : Builds (sourceWord (false,true)) := by unfold Builds;decide +kernel
theorem buildEdited : Builds changed := by unfold Builds;decide +kernel

theorem sendEdited : inspect sends 158 9 (changed >>> 123)=true := by decide +kernel

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
