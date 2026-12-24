import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerLamp

/-!
The physical pulse address carries a complete command. The assigned path and receiver depend only on the dimension and address.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Launch (guide flight)
open Spine (Growing)

variable {d i j k l a b r x y z : Nat}

def radix (d : Nat) := 64*d
def rank (d r a b : Nat) := 1+(r+d*(a+radix d*b))
def address (d r a b : Nat) := 15*rank d r a b
def width (d : Nat) := 15*(d*(radix d*radix d))+2

theorem pack (p : r<d) (q : a<d) : r+d*b=a+d*k ↔ r=a ∧ b=k := by
  rw [Launch.quotient p,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt q,Nat.zero_add]

theorem separate (p : r<d) (q : x<d) (v : a<radix d) (w : y<radix d) :
    address d r a b=address d x y z ↔ r=x ∧ a=y ∧ b=z := by
  have e : address d r a b=address d x y z ↔
      r+d*(a+radix d*b)=x+d*(y+radix d*z) := by unfold address rank;omega
  rw [e,pack p q,pack v w]

theorem small (p : r<d) (q : a<radix d) (w : b<radix d) :
    address d r a b+2≤width d := by
  have t : a+radix d*b<radix d*radix d := by
    have y := Nat.mul_le_mul_left (radix d) w
    rw [Nat.mul_succ] at y
    omega
  have y := Nat.mul_le_mul_left d t
  rw [Nat.mul_succ] at y
  unfold address rank width
  omega

theorem startTime (p : r<d) (q : a<radix d) (w : b<radix d) :
    326940*rank d r a b≤Launch.horizon (width d) := by
  have e := small p q w
  unfold address at e
  unfold Launch.horizon
  omega

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
