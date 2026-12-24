import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionFixed

/-!
A fixed-width record family with a second preset that costs time but
has no effect on an occupied rear. Two complementary records will
cancel the residue displacement before the next frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Tag.Return (left paid cost fuel)

variable {u : Flow.Program} {G r h w v c : Nat}

def direct (G w t : Nat) := if t=w then G else 0
def adjust (G h t : Nat) := if t=0 then h else if t=1 then G-h else 0

/-- A clean slot boundary with v front increments and c total presets. -/
def Ready (u : Flow.Program) (r v c : Nat) :=
  Flow.state u 0 r=0 ∧ Flow.earned u 0 r=v ∧ fuel u r=c

def Slot (u : Flow.Program) (r G : Nat) (f : Nat → Nat) :=
  ∀a<G+G,u (r+a)=f a

theorem partialDirect (x : Ready u r v c) (p : Slot u r G (direct G w))
    (a : Nat) (z : a≤G+G) :
    Flow.state u 0 (r+a)=left G w a ∧ Flow.earned u 0 (r+a)=v+paid G w a ∧
      fuel u (r+a)=c+cost G w a := by
  induction a with
  | zero => simpa [left,paid,cost,Ready] using x
  | succ a ih =>
    obtain ⟨s,y,t⟩ := ih (by omega)
    rw [←Nat.add_assoc,Flow.state,Flow.earned,fuel,s,y,t,p a (by omega),direct]
    rcases Nat.lt_trichotomy a w with e|e|e
    · simp [Divide.reload,credit,left,paid,cost,Nat.le_of_lt e,
        Nat.succ_le_of_lt e,Nat.ne_of_lt e,Nat.add_assoc]
    · subst a
      simp [Divide.reload,credit,left,paid,cost,show ¬w+1≤w by omega,show w+1≤w+G by omega]
      omega
    have e₁ : ¬a≤w := by omega
    have e₂ : ¬a+1≤w := by omega
    by_cases b : a≤w+G
    · have j : w+G+1-a≠0 := by omega
      simp [Divide.reload,credit,left,paid,cost,e₁,e₂,Nat.ne_of_gt e,b,j,beq_eq_false_iff_ne.mpr j]
      split <;> omega
    simp [Divide.reload,credit,left,paid,cost,e₁,e₂,Nat.ne_of_gt e,b,show ¬a+1≤w+G by omega,
      show w+G+1-a=0 by omega]
    omega

theorem cleanDirect (l : w<G) (x : Ready u r v c) (p : Slot u r G (direct G w)) :
    Ready u (r+(G+G)) (v+G) (c+G) := by
  have b := partialDirect x p (G+G) (by omega)
  simpa [Ready,left,paid,cost,show ¬G+G≤w by omega,show ¬G+G≤w+G by omega,
    show w+G+1-(G+G)=0 by omega] using b

theorem halfDirect (l : w<G) (x : Ready u r v c) (p : Slot u r G (direct G w)) :
    Flow.earned u 0 (r+G)=v+(w+1) ∧ fuel u (r+G)=c+G := by
  have b := (partialDirect x p G (by omega)).2
  simpa [paid,cost,Nat.not_le_of_gt l] using b

theorem paidOut (l : w<G) (x : Ready u r v c) (p : Slot u r G (direct G w)) :
    Flow.state u 0 (r+(G+1))=w ∧ Flow.earned u 0 (r+(G+1))=v+(w+1) ∧
    fuel u (r+(G+1))=c+G := by
  have b := partialDirect x p (G+1) (by omega)
  simp only [left,paid,cost,if_neg (show ¬G+1≤w by omega)] at b
  split at b <;> omega

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
