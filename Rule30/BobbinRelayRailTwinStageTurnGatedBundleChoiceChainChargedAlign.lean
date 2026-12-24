import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedScan

/-!
A concurrent pair of markers aligns the eventual return at a whole number
of periods using only the finite residue phase and the first index trigger.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Tag.Return.Needle
open Flow.Paths (Point localStep)

variable {G d r k m t : Nat}

/-- A fixed arm is active for each finite residue. It leaves a whole
number of periods behind the eventual return, at least two slots. -/
def skip (d r : Nat) := 4*d-2*r
def dock (G d r : Nat) := stamp G (skip d r) (G*skip d r)

def beacon (G d r m : Nat) :=
  stamp G (skip d r+step d*m) (G*skip d r+slope G d 0*m)

def guide (G d r k t : Nat) :=
  stamp G (skip d r+(2*k+2*d*t)) (G*skip d r+(speed G*k+tailSpeed G d 0*t))

theorem lead (l : r<d) : 2*d+2≤skip d r ∧ skip d r+2*r=4*d := by
  rw [skip];omega

theorem enough {a : Nat} (g : 0<G) (l : r<d) (v : a≤G) :
    offset G d a r≤G*skip d r :=
  Nat.le_trans (ample g v l).2 (Nat.mul_le_mul_left G (lead l).1)

theorem launched (G d r : Nat) : beacon G d r 0=dock G d r := by
  simp [beacon,dock]

theorem guided (G d r k : Nat) :
    Flow.Paths.join (test G k) (dock G d r)=guide G d r k 0 := by
  rw [test,dock,guide,sum,Nat.mul_zero,Nat.mul_zero];congr 1 <;> omega

theorem beaconStride (G d r m : Nat) :
    beacon G d r (m+1)=Flow.Paths.join (beacon G d r m)
      (stamp G (step d) (slope G d 0)) := by
  simp only [beacon,sum,Nat.mul_succ,Nat.add_assoc]

theorem guideStride (G d r k t : Nat) :
    guide G d r k (t+1)=Flow.Paths.join (guide G d r k t)
      (stamp G (2*d) (tailSpeed G d 0)) := by
  simp only [guide,sum,Nat.mul_succ,Nat.add_assoc]

theorem docked (g : 0<G) (p : 0<d) :
    guide G d r k t=beacon G d r m ↔ k=m ∧ k=t := by
  rw [guide,beacon,Tag.Return.Needle.same g,←cross p (Nat.zero_le G)]
  omega

def travel (d k n : Nat) := skip d (k%d)+step d*k+4*d*n

theorem aligned (p : 0<d) (k n : Nat) :
    travel d k n = (2*d)*(2+k+2*n+k/d) := by
  have l := lead (Nat.mod_lt k p)
  have y := Nat.mod_add_div k d
  have v : 2*d*2=4*d := by omega
  have u : 2*d*(2*n)=4*d*n := by rw [←Nat.mul_assoc,v]
  rw [travel,step,Nat.add_mul,Nat.mul_add,Nat.mul_add (2*d),Nat.mul_add (2*d),
    v,u,Nat.mul_assoc 2 d (k/d)]
  omega

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
