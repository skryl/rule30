import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedRelay

/-!
A final contact returns to a whole number of stock periods. The unused
front at this event is the scaled observed output. The wait depends on
the input and opcode, while the follower merely advances until contact.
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

variable {G d r k a t n m : Nat}

/-- A beacon and guide meeting starts the main track. The output
coincidence starts a second track on one ray, after a bounded shift. -/
def main (G d r k m : Nat) :=
  Flow.Paths.join (beacon G d r k) (stamp G (4*d*m) (pitch G d*m))

def follower (G d a r k n t : Nat) :=
  Flow.Paths.join
    (Flow.Paths.join (Flow.Paths.join (ahead G d a r k n) (extra G))
      (stamp G (skip d r-2) 0)) (stamp G 0 t)

def wait (G d a r k : Nat) := a*k + (G*skip d r-offset G d a r)

theorem mainLaunch (G d r k : Nat) :
    main G d r k 0=beacon G d r k := by simp [main,beacon,sum]

theorem mainStride (G d r k m : Nat) :
    main G d r k (m+1)=Flow.Paths.join (main G d r k m)
      (stamp G (4*d) (pitch G d)) := by
  simp only [main,beacon,sum,Nat.mul_succ,Nat.add_assoc]

theorem followerLaunch (G d a r k n : Nat) :
    follower G d a r k n 0=Flow.Paths.join
      (Flow.Paths.join (ahead G d a r k n) (extra G))
      (stamp G (skip d r-2) 0) := by
  simp only [follower,ahead,output,enterSum,rest,sum,Nat.add_zero]

theorem followerStride (G d a r k n t : Nat) :
    follower G d a r k n (t+1)=Flow.Paths.join (follower G d a r k n t) (stamp G 0 1) := by
  simp only [follower,ahead,output,enterSum,rest,sum,Nat.add_zero,Nat.add_assoc]

theorem slopeDiff (u : a≤G) (d k : Nat) :
    slope G d a*k+a*k=slope G d 0*k := by
  rw [straight G d u k,slope,Nat.sub_zero,Nat.add_mul,Nat.mul_assoc]

theorem landed (g : 0<G) (l : r<d) (u : a≤G) :
    follower G d a r k n t=main G d r k m ↔ n=m ∧ t=wait G d a r k := by
  rw [follower,ahead,output,enterSum,rest,sum,sum,main,beacon,sum,Tag.Return.Needle.same g]
  have h := (lead l).1
  have e := enough g l u
  have v := slopeDiff u d k
  rw [Nat.mul_zero,wait]
  constructor
  · rintro ⟨x,y⟩
    have s : n=m := Nat.eq_of_mul_eq_mul_left (show 0<4*d by omega) (by omega)
    subst m
    omega
  rintro ⟨rfl,rfl⟩
  omega

def spent (G d k n : Nat) :=
  G*skip d (k%d) + slope G d 0*k + pitch G d*n

def endpoint (G d k n : Nat) := stamp G (travel d k n) (spent G d k n)

theorem arrive (G d k n : Nat) :
    main G d (k%d) k n=endpoint G d k n := by
  rw [main,beacon,sum,endpoint,travel,spent]

theorem solvent (g : 0<G) (p : 0<d) (k n : Nat) :
    spent G d k n+factor G*n=factor G*k+G*travel d k n := by
  have y := congrArg (·*n) (roomPitch g p).2
  dsimp only at y
  rw [Nat.add_mul,Nat.mul_assoc G] at y
  have h := straight G d (Nat.zero_le G) k
  rw [Nat.zero_mul] at h
  rw [spent,travel,Nat.mul_add G,Nat.mul_add G]
  omega

theorem advancing (g : 0<G) (p : 0<d) (k n : Nat) : 0<(endpoint G d k n).1 := by
  have t : 0<travel d k n := by
    rw [aligned p]
    have := Nat.zero_le (k/d)
    exact Nat.mul_pos (by omega) (by omega)
  have u := Nat.mul_pos g t
  dsimp only [endpoint,stamp]
  omega

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
