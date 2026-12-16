import Rule30.CouplerFlarePattern

/-! Five separately evaluated finite trajectories. The two edits
at launch times toggle the leading cell of the generated flag.
The change at tick 1230 erases the actual data low at the port. -/
namespace Rule30.Coupler.FlareMark.Repeat
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def blank (_ : Nat) : Nat := 0
def erase (t : Nat) := if t=1230 then (1:Nat) <<< 15511 else 0
def early (t : Nat) := if t=170 then (1:Nat) <<< 16750 else 0
def late (m : Nat → Nat) (t : Nat) := if t=2878 then (1:Nat) <<< 16743 else m t

def hits (m : Nat → Nat) := patternAt (samples m)

theorem ordinaryHits : hits blank=((1:Nat) <<< 2641) ||| ((1:Nat) <<< 16536) := by
  decide +kernel

theorem droppedHits : hits erase=(1:Nat) <<< 16105 := by decide +kernel

theorem firstVeto : hits early=0 := by decide +kernel

theorem secondVeto : hits (late blank)=(1:Nat) <<< 2641 := by decide +kernel

end Rule30.Coupler.FlareMark.Repeat
