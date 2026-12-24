import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandem

/-!
Periodic stride schedules and the bounded pauses at the two changes
of sensor. The two probes always consume equal physical time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {G d i a c : Nat}

/-- A coarse quotient is used only in trajectory proofs. Probe stride
patterns repeat after a bounded number of steps. -/
def coarse (G k : Nat) := k/cycle G
def phase (G k : Nat) := k%cycle G
def correction (G d x : Nat) := d*(x/scale G+1)
def wait (G d x : Nat) := cycle G*correction G d x-d*x

def extra (G d k : Nat) := d*(8*coarse G k)
def outward (G d k : Nat) := k+extra G d k
def drift (G d : Nat) (first : Bool) (k : Nat) :=
  if first then d*coarse G k else d*coarse G k+d*coarse G k
def seen (G d : Nat) (first : Bool) (k : Nat) := outward G d k+drift G d first k
def depart (G d k : Nat) := cycle G*outward G d k+d*k

def wheel (G d a c t : Nat) := coarse G t+(a*t+c)/(d*cycle G)
def residue (G d a c t : Nat) := phase G ((a*t+c)/d)
def scan (G d a c t : Nat) := (2*d-1)*t+d*(4*wheel G d a c t)

theorem positive (g : 2≤G) : 0<scale G ∧ G<cycle G ∧ 0<cycle G := by
  unfold cycle scale cost;omega

theorem split (G k : Nat) : phase G k+cycle G*coarse G k=k := Nat.mod_add_div ..

theorem cover (g : 2≤G) (d x : Nat) :
    d≤correction G d x ∧ d*x≤scale G*correction G d x := by
  have l := (positive g).1
  have e := Nat.mod_add_div x (scale G)
  have r := Nat.mod_lt x l
  have a : x≤scale G*(x/scale G+1) := by rw [Nat.mul_succ];omega
  rw [correction,Nat.mul_left_comm (scale G) d]
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _),Nat.mul_le_mul_left d a⟩

theorem delay (g : 2≤G) (d x : Nat) :
    cost G*correction G d x≤wait G d x ∧
    wait G d x+d*x=cycle G*correction G d x := by
  have := (cover g d x).2
  rw [wait,cycle,Nat.add_mul]
  omega

theorem identity (G d k : Nat) :
    d*phase G k+cycle G*(d*coarse G k)=d*k := by
  rw [Nat.mul_left_comm (cycle G) d,←Nat.mul_add,split]

theorem turns (G d a c : Nat) :
    wheel G d a c 0=c/(d*cycle G) ∧ scan G d a c 0=d*(4*(c/(d*cycle G))) := by
  simp [scan,wheel,coarse]

theorem first (p : 0<d) (u : c<cycle G) (a : Nat) :
    wheel G d a c 0=0 ∧ scan G d a c 0=0 := by
  have m := Nat.le_mul_of_pos_left (cycle G) p
  rw [(turns G d a c).1,(turns G d a c).2,Nat.div_eq_of_lt (by omega),Nat.mul_zero]
  trivial

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
