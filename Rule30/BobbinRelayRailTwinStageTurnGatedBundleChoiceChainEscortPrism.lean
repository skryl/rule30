import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconFixed

/-!
A simultaneous raw second sample in a different part of the same row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {r t c g : Nat}

/-- A fixed spatial reflection on each row of the frame lattice. -/
def image (r t : Nat) := (2*t+24685-24685*r)/24686

def mirror (p : Point) : Point :=
  (p.1,543348*image (p.2/543348) (p.1/15))

def dark (y : Row) (p : Point) := !(tap y (mirror p))

theorem reflect (r t : Nat) :
    mirror (Tandem.point 3 r t)=Tandem.point 3 (image r t) t := by
  rw [mirror,Tandem.point,Tandem.point]
  dsimp only
  rw [show 181116*3=543348 by decide,Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide)]

theorem bounds (p : 1008000≤r) (h : 2*c≤r)
    (a : 24684*r+c≤t) (b : t≤24686*r+c) :
    24672*image r t≤t ∧
    2*t≤24686*image r t+24685*r ∧
    24686*image r t+24685*r≤2*t+24685 := by
  unfold image
  omega

theorem firstLow (p : 1008000≤r) (h : 2*c≤r)
    (a : 24684*r+c≤t) (b : t≤24686*r+c)
    (e : t+c=24685*r+g)
    (d : g=0 → 24686 ∣ r+2*c) :
    24672*image r t≤t ∧ t≤24686*image r t+c ∧
    (t=24686*image r t+c ↔ g=0) := by
  obtain ⟨z,l,w⟩ := bounds p h a b
  refine ⟨z,by omega,fun y => by omega,?_⟩
  intro y
  obtain ⟨k,q⟩ := d y
  omega

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
