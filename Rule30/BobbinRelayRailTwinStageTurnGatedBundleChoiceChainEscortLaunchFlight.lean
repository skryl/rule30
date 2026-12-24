import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchFields

/-!
Every instruction selects a single straight path after the stationary window. Each possible affine branch gives its own intercept and stride.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

variable {G d i m q n a b : Nat}

def check (G d i : Nat) := beat G ((d-1)*i) ((scale G*(d-1)+1)*i)
def guide (G d i n : Nat) := Flow.Paths.join (check G d i) (Spine.beam G n)
def flight (G d r b a q : Nat) := guide G d (r+d*q) (b+a*q)

theorem path (G d i n : Nat) :
    guide G d i n=beat G ((d-1)*i+n) ((scale G*(d-1)+1)*i+(scale G-1)*n) := by
  rw [guide,check,Spine.beam,Balanced.sum]

theorem additive (G d i m n q : Nat) :
    Flow.Paths.join (guide G d i n) (guide G d m q)=guide G d (i+m) (n+q) := by
  rw [path,path,path,Balanced.sum,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  congr 1 <;> omega

theorem initialPath (G d r b a : Nat) :
    flight G d r b a 0=guide G d r b := by simp [flight]

theorem follows (G d r b a q : Nat) :
    flight G d r b a (q+1)=Flow.Paths.join (flight G d r b a q) (guide G d d a) := by
  rw [flight,flight,additive,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]

theorem balance (v : 2≤G) (i n d : Nat) :
    (scale G*(d-1)+1)*i+(scale G-1)*n+n=scale G*((d-1)*i+n)+i := by
  have y := constant v n
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,←Nat.mul_assoc (scale G)]
  omega

theorem same (v : 2≤G) (h : 0<d) :
    guide G d i n=guide G d m q ↔ i=m ∧ n=q := by
  rw [path,path,Balanced.same (by omega)]
  constructor
  · rintro ⟨r,z⟩
    have y := balance v i n d
    have w := balance v m q d
    rw [r,z] at y
    have u : d*i=(d-1)*i+i := by
      rw [←Nat.succ_mul,show (d-1).succ=d by omega]
    have b : d*m=(d-1)*m+m := by
      rw [←Nat.succ_mul,show (d-1).succ=d by omega]
    have s : i=m := Nat.eq_of_mul_eq_mul_left h (by omega)
    omega
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
