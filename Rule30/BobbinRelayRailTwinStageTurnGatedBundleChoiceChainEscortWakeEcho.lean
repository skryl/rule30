import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakePack

/-!
After any clock candidate, its next serial command reaches a discharged origin in at most d further frames.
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

variable {G d i n : Nat}

def lag (d n : Nat) := d-n%d
def epoch (d i n : Nat) := 2*i+n+(n/d+1)
def closing (G d n : Nat) := beat G (lag d n) (scale G*lag d n)
def listen (G d n : Nat) :=
  Flow.Paths.join (Junction.mark G (Junction.pace G d) n) (closing G d n)
def echo (G d i n : Nat) :=
  Flow.Paths.join (guide G d i (d*n)) (listen G d n)

theorem together (p : 0<d) (n : Nat) :
    0<lag d n ∧ lag d n≤d ∧ n+lag d n=d*(n/d+1) := by
  have t := Nat.mod_lt n p
  have q := Nat.mod_add_div n d
  rw [lag,Nat.mul_succ]
  omega

theorem later (p : 0<d) (i n j : Nat) :
    epoch d i (n+d*j)=epoch d i n+(d+1)*j := by
  rw [epoch,epoch,Nat.add_mul_div_left _ _ p,Nat.succ_mul d j]
  omega

theorem aligned (p : 0<d) (i n : Nat) :
    2*d*i+d*n+(n+lag d n)=d*epoch d i n := by
  rw [(together p n).2.2,epoch,Nat.mul_add d (2*i+n),Nat.mul_add d (2*i),
    Nat.mul_left_comm d 2,Nat.mul_assoc 2 d i]

theorem atAxis (v : 2≤G) (p : 0<d) (i n : Nat) :
    echo G d i n=axis G d (d*i) (epoch d i n) := by
  have b := clockBalance v d i (d*n)
  rw [echo,(forms G d 0 0 i 0 (d*n)).2,listen,Junction.mark,closing,
    Balanced.sum,Balanced.sum,axis,←aligned p, Tandem.cycle,Nat.add_mul (Tandem.cost G),Nat.add_assoc (Tandem.cost G*_),
    Tandem.shape]
  rw [Junction.pace,Nat.add_mul,Nat.mul_add,Nat.mul_add (scale G) n]
  exact congrArg (beat G _) (by omega)

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
