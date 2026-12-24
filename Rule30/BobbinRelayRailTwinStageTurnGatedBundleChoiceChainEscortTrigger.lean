import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchSnapshot

/-!
One isolated nonzero rear at a chosen rank. The rest of the slot exactly compensates its duration, front gain and physical width.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat base arm direct adjust)
open Flow.Paths (Point tap localStep)
open Launch (guide flight)
open Spine (Growing)

open Tag.Return (fuel)

variable {u : Flow.Program} {G r w v c t : Nat}

/-- An isolated one-pulse preset followed later by the remaining ballast. -/
def slot (G w t : Nat) := if t=w then 1 else if t=G then G-1 else 0

def rear (w t : Nat) := if t=w+1 then 1 else 0
def earned (w t : Nat) := if t≤w+1 then t else t-1
def used (w t : Nat) := if w<t then 1 else 0

theorem atRank (x : Balanced.Ready u r v c) (p : Balanced.Slot u r G (slot G w)) (t : Nat) (l : t≤G) :
    Flow.state u 0 (r+t)=rear w t ∧
    Flow.earned u 0 (r+t)=v+earned w t ∧ fuel u (r+t)=c+used w t := by
  induction t with
  | zero => simpa [Balanced.Ready,rear,earned,used] using x
  | succ t ih =>
    obtain ⟨a,b,h⟩ := ih (by omega)
    rw [←Nat.add_assoc,Flow.state,Flow.earned,fuel,a,b,h,p t (by omega),
      slot,if_neg (show t≠G by omega)]
    by_cases e : t=w
    · subst t
      simp [rear,Divide.reload,credit,earned,used,Nat.add_assoc]
    by_cases z : t=w+1
    · subst t
      simp [rear,Divide.reload,credit,earned,used,show ¬w+1≤w by omega,show w<w+1+1 by omega]
    simp only [rear,if_neg z,Divide.reload,if_pos rfl,if_neg e,credit,beq_self_eq_true,
      Bool.toNat_true,earned,used]
    by_cases b : t<w
    · simp [show t+1≠w+1 by omega,show t≤w+1 by omega,show t+1≤w+1 by omega,
        show ¬w<t by omega,show ¬w<t+1 by omega,Nat.add_assoc]
    simp [show t+1≠w+1 by omega,show ¬t≤w+1 by omega,show ¬t+1≤w+1 by omega,
      show w<t by omega,show w<t+1 by omega]
    omega

theorem middle (l : w+2≤G) (x : Balanced.Ready u r v c) (p : Balanced.Slot u r G (slot G w)) :
    Balanced.Ready u (r+G) (v+(G-1)) (c+1) := by
  have h := atRank x p G (Nat.le_refl _)
  simpa [Balanced.Ready,rear,earned,used,show G≠w+1 by omega,show ¬G≤w+1 by omega,show w<G by omega] using h

theorem tail (l : w+2≤G) (x : Balanced.Ready u r v c) (p : Balanced.Slot u r G (slot G w))
    (t : Nat) (b : t<G) :
    Flow.state u 0 (r+G+1+t)=G-1-t ∧
    Flow.earned u 0 (r+G+1+t)=v+G ∧ fuel u (r+G+1+t)=c+G := by
  induction t with
  | zero =>
    obtain ⟨a,g,h⟩ := middle l x p
    rw [Nat.add_zero,Flow.state,Flow.earned,fuel,a,g,h,p G (by omega),slot,if_neg (by omega),
      if_pos rfl]
    simp [Divide.reload,credit]
    omega
  | succ t ih =>
    obtain ⟨a,g,h⟩ := ih (by omega)
    have s : G-1-t≠0 := by omega
    rw [←Nat.add_assoc,Flow.state,Flow.earned,fuel,a,g,h,
      show r+G+1+t=r+(G+1+t) by omega,p _ (by omega),slot,if_neg (by omega),if_neg (by omega)]
    simp [Divide.reload,credit,s,beq_eq_false_iff_ne.mpr s]
    omega

theorem cleared (l : w+2≤G) (x : Balanced.Ready u r v c) (p : Balanced.Slot u r G (slot G w)) :
    Balanced.Ready u (r+(G+G)) (v+G) (c+G) := by
  have h := tail l x p (G-1) (by omega)
  rw [show r+G+1+(G-1)=r+(G+G) by omega,Nat.sub_self] at h
  exact h

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
