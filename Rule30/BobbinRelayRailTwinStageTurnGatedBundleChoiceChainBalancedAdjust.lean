import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalanced

/-!
The occupied rear discards a second preset. This allows a programmable
front gain between G and 2G−1 at exactly the same duration and ray
width as a standard direct slot.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Tag.Return (fuel)

variable {u : Flow.Program} {G r h v c : Nat}

/-- Preset at record zero loads the rear. The immediately following
preset is physically present but arrives at an occupied rear. Its
length adjusts the duration without undoing the first load. -/
theorem loaded (l : 0<h) (m : h≤G) (x : Ready u r v c)
    (p : Slot u r G (adjust G h)) :
    Flow.state u 0 (r+1)=h ∧ Flow.earned u 0 (r+1)=v+1 ∧ fuel u (r+1)=c+h ∧
    u (r+1)=G-h := by
  have a := p 0 (by omega)
  have b := p 1 (by omega)
  simp only [Nat.add_zero,adjust,if_true,Nat.one_ne_zero,if_false] at a b
  rw [Flow.state,Flow.earned,fuel,x.1,x.2.1,x.2.2,a,b]
  simp [credit,Divide.reload]

theorem balance (l : 0<h) (m : h≤G) (x : Ready u r v c)
    (p : Slot u r G (adjust G h)) (a : Nat) (z : a+1≤G+G) :
    Flow.state u 0 (r+(a+1))=h-a ∧ Flow.earned u 0 (r+(a+1))=v+1+(a-h) ∧
    fuel u (r+(a+1))=c+(if a=0 then h else G) := by
  induction a with
  | zero =>
    obtain ⟨w,y,t,_⟩ := loaded l m x p
    exact ⟨w,by simpa using y,t⟩
  | succ a ih =>
    obtain ⟨w,y,t⟩ := ih (by omega)
    rw [←Nat.add_assoc r,Flow.state,Flow.earned,fuel,w,y,t,p (a+1) (by omega)]
    by_cases e : a=0
    · subst a
      simp [adjust,Divide.reload,credit,Nat.ne_of_gt l,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt l)]
      omega
    have a₁ : a+1≠1 := by omega
    by_cases s : h≤a
    · simp [adjust,Divide.reload,credit,e,a₁,Nat.sub_eq_zero_of_le s]
      omega
    have b : h-a≠0 := by omega
    simp [adjust,Divide.reload,credit,e,a₁,b,beq_eq_false_iff_ne.mpr b]
    omega

theorem cleanAdjust (l : 0<h) (m : h≤G) (x : Ready u r v c)
    (p : Slot u r G (adjust G h)) :
    Ready u (r+(G+G)) (v+(2*G-h)) (c+G) := by
  have y := balance l m x p (G+G-1) (by omega)
  rw [show G+G-1+1=G+G by omega,if_neg (by omega)] at y
  unfold Ready
  omega

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
