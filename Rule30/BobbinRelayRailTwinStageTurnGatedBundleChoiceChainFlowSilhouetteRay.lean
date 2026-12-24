import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouettePhase

/-! Each record has two marked crossings and a test five ticks after the second one. Their intervening speeds are chosen from one and two. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Silhouette

open Paths (Point tap)

variable {u : Program} {j r t : Nat}

def ramp (d b t : Nat) :=
  t+min t (1120-wait b)+min (t-(wait b+lag b)) (6606+547*d)

theorem through (d b : Nat) :
    ramp d b 0=0 ∧ ramp d b (wait b)=1120 ∧
    ramp d b (wait b+5)=1125+(5-lag b) ∧
    ramp d b (travel d b)=size d := by
  have w := length b
  have a : travel d b=wait b+14070+1140*d := by unfold travel wait rate;omega
  rw [a]
  unfold ramp size span
  omega

theorem fast (d b t : Nat) :
    ramp d b t+1 ≤ ramp d b (t+1) ∧ ramp d b (t+1) ≤ ramp d b t+2 := by
  have w := length b
  unfold ramp
  omega

def ray (u : Program) (j t : Nat) :=
  let r := index u j t
  distance u r+ramp (u r) (state u j r) (t-hitTime u j r)

theorem atStart (u : Program) (j r : Nat) :
    ray u j (hitTime u j r)=distance u r := by
  dsimp only [ray]
  rw [unique (Nat.le_refl _) (strictStep u j r),Nat.sub_self,(through _ _).1,Nat.add_zero]

theorem inside (h : t<travel (u r) (state u j r)) :
    ray u j (hitTime u j r+t)=distance u r+ramp (u r) (state u j r) t := by
  dsimp only [ray]
  rw [unique (Nat.le_add_right _ t) (by rw [advance];omega),Nat.add_sub_cancel_left]

theorem segment (h : t≤travel (u r) (state u j r)) :
    ray u j (hitTime u j r+t)=distance u r+ramp (u r) (state u j r) t := by
  rcases Nat.lt_or_eq_of_le h with e|e
  · exact inside e
  rw [e,←advance,atStart,distance,(through _ _).2.2.2]

theorem motion (u : Program) (j t : Nat) :
    ray u j t+1≤ray u j (t+1) ∧ ray u j (t+1)≤ray u j t+2 := by
  obtain ⟨a,b⟩ := bracket u j t
  generalize index u j t=r at a b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [advance] at b
  rw [Nat.add_assoc,segment (by omega),segment (by omega)]
  have := fast (u r) (state u j r) k
  omega

theorem probeMark (u : Program) (j r : Nat) :
    ray u j (hitTime u j r+wait (state u j r))=distance u r+1120 ∧
    ray u j (hitTime u j r+wait (state u j r)+5)=distance u r+1125+(5-lag (state u j r)) := by
  have h := positive (u r) (state u j r)
  have l := length (state u j r)
  rw [Nat.add_assoc,inside (by omega),inside (by omega),(through _ _).2.2.1,(through _ _).2.1]
  omega

end Silhouette

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
