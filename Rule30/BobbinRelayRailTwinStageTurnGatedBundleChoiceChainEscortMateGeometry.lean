import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateContact

/-!
Command-dependent motion uses a fixed pair of wait and return strides in each arm.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {d r r' k k' h m : Nat} {s : Bool}

def covered (d r k : Nat) := gear d*k≤14*r
def part (d r k : Nat) := beat 3 r (14*r-gear d*k)

theorem combine (a : covered d r k) (b : covered d r' k') :
    Flow.Paths.join (part d r k) (part d r' k')=part d (r+r') (k+k') := by
  unfold covered at *
  rw [part,part,part,Balanced.sum,Nat.mul_add (gear d)]
  congr 1;omega

theorem budget (e : Dwell.lane h) (s : Bool) (d m : Nat) :
    gear d*m≤2*(pace d s h*m) := by
  have y := Nat.mul_le_mul_right m (rates s e d).2.2.1
  rw [Nat.mul_assoc] at y
  exact y

def indexAt (d : Nat) (s : Bool) (h m k : Nat) := weight d s*m+pace d s h*(m+k)
def mark (d : Nat) (s : Bool) (h m : Nat) := part d (offset d s h m) m
def pulse (d : Nat) (s : Bool) (h m k : Nat) := part d (indexAt d s h m k) (m+k)
def runIn (d : Nat) (s : Bool) (h : Nat) := part d (spread d s h+tag s h-h) 1
def again (d : Nat) (s : Bool) (h : Nat) := part d (spread d s h) 1
def exitTo (d : Nat) (s : Bool) (h : Nat) := part d (pace d s h-tag s h) 1
def retreat (d : Nat) (s : Bool) (h : Nat) := part d (pace d s h) 1

theorem markBudget (e : Dwell.lane h) (s : Bool) (d m : Nat) : covered d (offset d s h m) m := by
  have := budget e s d m
  rw [covered,offset,spread,Nat.add_mul]
  omega

theorem pulseBudget (e : Dwell.lane h) (s : Bool) (d m k : Nat) :
    covered d (indexAt d s h m k) (m+k) := by
  have := budget e s d (m+k)
  unfold covered indexAt
  omega

theorem localPart (d r k : Nat) : localStep (part d r k) := Balanced.localBeat ..

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
