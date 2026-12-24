import Rule30.TwoProbeWall
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismImage

/-! The comparison uses a different table on the normalized geometry.
The guard offset on the first arm is held constant and stripped off.
The two-arm slope, carry, reflection and displacement constraints remain. -/
namespace Rule30.Two.ProbeWall
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

def vector (m : Motion) : Prism.Move := ⟨.gate 0,m.shift.r,24686*m.shift.k⟩

theorem slopes {d : Nat} (b : 882 ≤ d) (m : Motion) :
    Prism.Safe d (.gate 0) (vector m) := by
  have h := allowed m
  have a := (Prism.levels b).2.2
  unfold Allowed at h
  dsimp only [Prism.Safe,vector]
  omega

theorem fold {p : Cursor} (h : Aligned p) :
    Prism.image p.r (24686*p.k)=p.f ∧
      (Prism.residue p.r (24686*p.k)).val=24685 := by
  refine ⟨image h,?_⟩
  unfold Aligned at h
  dsimp only [Prism.residue]
  omega

def normalized (p : Cursor) : Prism.Cursor := ⟨370290*p.k,543348*p.r,543348*p.f⟩

theorem motion (m : Motion) :
    Prism.displacement ⟨.gate 0,⟨24685,by decide⟩⟩ (vector m)=normalized m.shift := by
  have a := (allowed m).1
  have b := (fold a).1
  unfold Aligned at a
  have f : (24685+(2*(24686*m.shift.k)-24685*m.shift.r))/24686=m.shift.f := by
    unfold Prism.image at b
    omega
  dsimp only [Prism.displacement,Prism.advance,vector,normalized]
  rw [f,Nat.add_sub_cancel,Nat.add_sub_cancel,←Nat.mul_assoc 15]

end Rule30.Two.ProbeWall
