import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteShape

/-! The model gives both unary trains up to and including the terminating pulse, together with the independent sign at the terminal pulse. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Silhouette

open Paths (Point tap)

variable {u : Program} {j k r z : Nat}

def firstPoint (u : Program) (r z : Nat) : Point :=
  (elapsed u r+15*z,distance u r)
def creditPoint (u : Program) (r z : Nat) : Point :=
  (elapsed u r+780+15*z,distance u r+1120)
def signedPoint (u : Program) (r z : Nat) : Point :=
  (elapsed u r+780+15*z+5,distance u r+1119)

theorem firstLow (h : Lap u j k) (i r : Nat) :
    tip u j k i (elapsed u r+15*(i+earned u j r))=↑(distance u r) := by
  rw [show elapsed u r+15*(i+earned u j r)=hitTime u j r+15*i by unfold hitTime;omega,
    deferred h,atStart]

theorem secondLow (h : Lap u j k) (i r : Nat) :
    let c := credit (i+earned u j r) (state u j r)
    tip u j k i (elapsed u r+780+15*c)=↑(distance u r+1120 : Nat) ∧
    tip u j k i (elapsed u r+780+15*c+5)=↑(distance u r+1125+(5-lag (state u j r)):Nat) := by
  intro c
  have x : elapsed u r+780+15*c=hitTime u j r+wait (state u j r)+15*i := by
    dsimp only [c,credit,hitTime,wait,extra]
    omega
  obtain ⟨a,b⟩ := probeMark u j r
  rw [x,show hitTime u j r+wait (state u j r)+15*i+5=
      hitTime u j r+wait (state u j r)+5+15*i by omega,deferred h,deferred h,a,b]
  exact ⟨rfl,rfl⟩

theorem trainRule (u : Program) (j k i t w a : Nat)
    (e : tip u j k i (t+15*a)=↑w) (l : z≤a) :
    bit u j k i (t+15*z,w)=(z != a) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [bit]
  rw [decide_eq_true_eq,bne_iff_ne]
  rcases Nat.lt_or_eq_of_le l with d|d
  · have := increasing u j k i (show t+15*z<t+15*a by omega)
    omega
  subst z
  omega

theorem frontTrain (h : Lap u j k) (i : Nat) (l : z≤i+earned u j r) :
    bit u j k i (firstPoint u r z)=(z != i+earned u j r) :=
  trainRule _ _ _ _ _ _ _ (firstLow h i r) l

theorem backTrain (h : Lap u j k) (i : Nat) (l : z≤credit (i+earned u j r) (state u j r)) :
    bit u j k i (creditPoint u r z)=(z != credit (i+earned u j r) (state u j r)) :=
  trainRule _ _ _ _ _ _ _ (secondLow h i r).1 l

theorem signed (h : Lap u j k) (i r : Nat) :
    bit u j k i (signedPoint u r (credit (i+earned u j r) (state u j r)))=(state u j r != 0) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [bit,signedPoint]
  rw [decide_eq_true_eq,bne_iff_ne,(secondLow h i r).2]
  unfold lag
  split <;> omega

end Silhouette

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
