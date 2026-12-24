import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedRaw

/-!
Meeting a moving track. The multiplier selects two strides from
finite banks. Neither depends on the residue of the input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point localStep tap)
open Charged.Dual (identical shift)

variable {G d a i k j t m : Nat}

def speed (G d a : Nat) := scale G*d-a
def lead (G d a m : Nat) := beat G (pitch d*m) (slope G d a*m)
def tail (G d a k t : Nat) := beat G (k+d*t) (pace G*k+speed G d a*t)

theorem paidSpeed (g : 0<G) (p : 0<d) (u : a≤G) (t : Nat) :
    speed G d a*t+a*t=scale G*(d*t) := by
  have c : scale G≤scale G*d := Nat.le_mul_of_pos_right _ p
  rw [←Nat.add_mul,speed,Nat.sub_add_cancel (by unfold scale at *;omega),Nat.mul_assoc]

theorem cross (g : 0<G) (p : 0<d) (u : a≤G) :
    tail G d a k t=lead G d a m ↔ k=m ∧ k=t := by
  rw [tail,lead,same g]
  have v := paidSpeed g p u t
  have h := straight g u d m
  have z : pitch d*m=d*m+m := by rw [pitch,Nat.succ_mul]
  rw [pace,Nat.succ_mul]
  constructor
  · rintro ⟨c,b⟩
    have e := congrArg (scale G*·) c
    dsimp only at e
    rw [Nat.mul_add] at e
    by_cases f : k<m
    · have l : m≤t := by
        apply Classical.byContradiction;intro r
        have := Nat.mul_le_mul_left d (show t≤m by omega)
        omega
      have := Nat.mul_le_mul_left a l
      omega
    by_cases f : m<k
    · have l : t≤m := by
        apply Classical.byContradiction;intro r
        have := Nat.mul_le_mul_left d (show m≤t by omega)
        omega
      have := Nat.mul_le_mul_left a l
      omega
    have r : k=m := by omega
    subst k
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left p (by omega)⟩
  rintro ⟨rfl,rfl⟩
  rw [z,Nat.mul_add] at h
  omega

theorem start (G d a k : Nat) :
    lead G d a 0=(0,0) ∧ tail G d a k 0=gate G k := by
  simp [lead,tail,gate,beat,Tag.Return.Needle.stamp]

theorem steps (G d a t k : Nat) :
    lead G d a (t+1)=Flow.Paths.join (lead G d a t) (beat G (pitch d) (slope G d a)) ∧
    tail G d a k (t+1)=Flow.Paths.join (tail G d a k t) (beat G d (speed G d a)) := by
  simp only [lead,tail,sum,Nat.mul_succ,Nat.add_assoc,and_self]

theorem nextScan (G k j : Nat) :
    gate G (k+1)=Flow.Paths.join (gate G k) (beat G 1 (pace G)) ∧
    code G k 0=Flow.Paths.join (gate G k) (Tag.Return.Needle.slab G) ∧
    code G k (j+1)=Flow.Paths.join (code G k j) (Tag.Return.Needle.stamp G 0 1) := by
  simp only [gate,sum,code,Tag.Return.Needle.enterSum,Nat.mul_succ,Nat.add_zero,Nat.add_assoc]
  exact ⟨trivial,rfl,trivial⟩

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
