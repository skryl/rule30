import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedRead

/-!
One contact starts the output scan at the correct place. At the index
trigger, a finite phase has the remainder. The observed opcode picks a
member of a finite family of rays already in flight. The alignment uses
no stored index or quotient.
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
open Flow.Paths (localStep Point)

variable {G d a k m t j b r : Nat}

def tailSpeed (G d a : Nat) := G*(2*d)-a

theorem passes (p : 0<d) (l : a≤G) (m : Nat) :
    tailSpeed G d a*m+a*m=G*(2*d*m) := by
  have u : G≤G*(2*d) := Nat.le_mul_of_pos_right _ (by omega)
  rw [←Nat.add_mul,tailSpeed,Nat.sub_add_cancel (by omega),Nat.mul_assoc]

theorem cross (p : 0<d) (l : a≤G) :
    (2*k+2*d*t=step d*m ∧ speed G*k+tailSpeed G d a*t=slope G d a*m) ↔
      k=m ∧ k=t := by
  have e : step d*m=2*d*m+2*m := by rw [step,Nat.add_mul]
  have s := straight G d l m
  have z := passes p l t
  have f : 0<factor G := by unfold factor;omega
  rw [rate]
  constructor
  · rintro ⟨u,v⟩
    have h := congrArg (G*·) u
    dsimp only at h
    rw [Nat.mul_add] at h
    by_cases y : k<m
    · have w := Nat.mul_lt_mul_of_pos_left y f
      have t₁ : m≤t := by
        apply Classical.byContradiction
        intro h
        have := Nat.mul_le_mul_left (2*d) (show t≤m by omega)
        omega
      have := Nat.mul_le_mul_left a t₁
      omega
    by_cases w : m<k
    · have w₁ := Nat.mul_lt_mul_of_pos_left w f
      have t₁ : t≤m := by
        apply Classical.byContradiction
        intro h
        have := Nat.mul_le_mul_left (2*d) (show m≤t by omega)
        omega
      have := Nat.mul_le_mul_left a t₁
      omega
    have g : k=m := by omega
    subst m
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (show 0<2*d by omega) (by omega)⟩
  rintro ⟨rfl,rfl⟩
  rw [e,Nat.mul_add] at s
  omega

def needle (G d a b t : Nat) := entry G (step d*t+1) (slope G d a*t+b)

def chase (G d a b k t : Nat) :=
  entry G (2*k + 2*d*t + 1) (speed G*k + tailSpeed G d a*t + b)

theorem hit (g : 0<G) (p : 0<d) (l : a≤G) :
    chase G d a b k t=needle G d a b m ↔ k=m ∧ k=t := by
  rw [chase,needle,sameEntry g,←cross p l]
  omega

theorem pointer (G d a r k n : Nat) :
    output G d a r k n =
      Flow.Paths.join (needle G d a (offset G d a r) k) (stamp G 0 (d*n)) := by
  rw [output,needle,enterSum,Nat.add_zero]

theorem armed (l : j≤b) (G d a k : Nat) :
    Flow.Paths.join (code G k j) (stamp G 1 (b-j))=chase G d a b k 0 := by
  rw [code,chase,enterSum,Nat.mul_zero,Nat.mul_zero];congr 1 <;> omega

theorem chaseStride (G d a b k t : Nat) :
    chase G d a b k (t+1)=
      Flow.Paths.join (chase G d a b k t) (stamp G (2*d) (tailSpeed G d a)) := by
  rw [chase,chase,enterSum,Nat.mul_succ,Nat.mul_succ];congr 1 <;> omega

theorem needleStride (G d a b t : Nat) :
    needle G d a b (t+1)=
      Flow.Paths.join (needle G d a b t) (stamp G (step d) (slope G d a)) := by
  rw [needle,needle,enterSum,Nat.mul_succ,Nat.mul_succ];congr 1 <;> omega

theorem openStride (G k : Nat) :
    test G (k+1)=Flow.Paths.join (test G k) (stamp G 2 (speed G)) := by
  rw [test,test,sum,Nat.mul_succ,Nat.mul_succ]

theorem firstCode (G k : Nat) :
    code G k 0=Flow.Paths.join (test G k) (slab G) := rfl

theorem codeStride (G k j : Nat) :
    code G k (j+1)=Flow.Paths.join (code G k j) (stamp G 0 1) := by
  simp only [code,enterSum,Nat.add_zero,Nat.add_assoc]

theorem outStride (G d a r k n : Nat) :
    output G d a r k (n+1)=
      Flow.Paths.join (output G d a r k n) (stamp G 0 d) := by
  simp only [output,enterSum,Nat.mul_succ,Nat.add_zero,Nat.add_assoc]

theorem localPeel (G b : Nat) :
    localStep (slab G) ∧ localStep (entry G 1 b) := by
  dsimp only [localStep,entry,slab,stamp,Flow.Paths.join]
  omega

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
