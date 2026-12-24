import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedAlign

/-!
A second pair of markers converts the raw unbounded successor duration
into spatial separation. The later marker starts on the observed low.
Only their meeting is used downstream.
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

variable {G d k a r m t n : Nat}

def pitch (G d : Nat) := G*(4*d)-factor G

theorem roomPitch (g : 0<G) (p : 0<d) :
    d≤pitch G d ∧ pitch G d+factor G=G*(4*d) := by
  have c : G≤G*d := Nat.le_mul_of_pos_right _ p
  have q : d≤G*d := Nat.le_mul_of_pos_left _ g
  rw [pitch,factor,←Nat.mul_assoc G 4 d,Nat.mul_comm G 4,Nat.mul_assoc]
  omega

def ahead (G d a r k m : Nat) :=
  Flow.Paths.join (output G d a r k 0) (stamp G (4*d*m) (pitch G d*m))

def catchup (G d a r k n t : Nat) :=
  Flow.Paths.join (output G d a r k n) (stamp G (4*d*t) ((pitch G d-d)*t))

theorem launchAhead (G d a r k : Nat) :
    ahead G d a r k 0=output G d a r k 0 := by
  simp [ahead,output,enterSum]

theorem launchCatch (G d a r k n : Nat) :
    catchup G d a r k n 0=output G d a r k n := by
  simp [catchup,output,enterSum]

theorem aheadStride (G d a r k m : Nat) :
    ahead G d a r k (m+1)=Flow.Paths.join (ahead G d a r k m)
      (stamp G (4*d) (pitch G d)) := by
  simp only [ahead,output,enterSum,Nat.mul_succ,Nat.add_assoc]

theorem catchStride (G d a r k n t : Nat) :
    catchup G d a r k n (t+1)=Flow.Paths.join (catchup G d a r k n t)
      (stamp G (4*d) (pitch G d-d)) := by
  simp only [catchup,output,enterSum,Nat.mul_succ,Nat.add_assoc]

theorem passed (g : 0<G) (p : 0<d) :
    catchup G d a r k n t=ahead G d a r k m ↔ n=m ∧ n=t := by
  have h := (roomPitch g p).1
  have y : (pitch G d-d)*t + d*t=pitch G d*t := by
    rw [←Nat.add_mul,Nat.sub_add_cancel h]
  rw [catchup,ahead,output,output,enterSum,enterSum,sameEntry g,Nat.mul_zero]
  constructor
  · rintro ⟨u,v⟩
    have h : t=m := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel u)
    subst m
    have l : n=t := Nat.eq_of_mul_eq_mul_left p (by omega)
    exact ⟨l,l⟩
  rintro ⟨rfl,rfl⟩
  omega

/-- Remaining part of a slot, from its center to the next start. -/
def extra (G : Nat) : Point := (14850*G,21796*G)

theorem localExtra (G : Nat) : localStep (extra G) := by
  dsimp only [localStep,extra];omega

theorem rest (G r z : Nat) :
    Flow.Paths.join (entry G r z) (extra G) = stamp G (r+1) z := by
  dsimp only [extra,entry,slab,stamp,Flow.Paths.join]
  rw [Nat.mul_succ]
  apply Prod.ext <;> dsimp <;> omega

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
