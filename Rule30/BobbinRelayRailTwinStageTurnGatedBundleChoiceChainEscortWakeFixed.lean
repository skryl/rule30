import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeSeed

/-!
Stationary readout on the fixed 719-label interpreter. This theorem supplies values given the two window starts, not a bounded local procedure selecting those starts.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

open Rule30.DoubleRelay.Bobbin
open Spine (fixedWidth entry)

def admitted (z k : Nat) (p : Point) :=
  Visit (Spine.installed z) fixedWidth Spine.program.d k p

def turnAt (z : Nat) (p b : Point) :=
  knocks (Spine.installed z) fixedWidth Spine.program.d p b

theorem first {z N : Nat} {b : Point} (a : turnAt z (0,0) b) (l : b.1≤N) :
    initial fixedWidth Spine.program.d N (station (Spine.installed z) b.1)=entry z :=
  capture (Spine.room Universal.program) (Balanced.loadedRow ..) a l

theorem fixed {z k N : Nat} {p q b c : Point} (u : admitted z k p) (w : admitted z (k+1) q)
    (a : turnAt z p b) (d : turnAt z q c) (l : c.1≤N) :
    value (Spine.installed z) fixedWidth Spine.program.d N b.1 c.1=
      iterateSource Spine.program.next (entry z) (k+1) :=
  source (i:=entry z) (Spine.room Universal.program) (Spine.growing Universal.program)
    (by unfold fixedWidth Spine.budget;omega) (Balanced.loadedRow ..) u w a d l

theorem widthFixed : length fixedWidth Spine.program.d=930630357143897904 := by
  rw [length,←width,Spine.dimensions.2.2]

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
