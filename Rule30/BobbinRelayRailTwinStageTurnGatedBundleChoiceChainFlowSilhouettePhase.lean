import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowFrame
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSensor

/-! Exact first-low dates for any sequence of divider records. The two delays within one record determine the speeds of a comparison field. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Silhouette

open Paths (Point tap)

variable {u : Program} {j k r : Nat}

def hitTime (u : Program) (j r : Nat) := elapsed u r+15*earned u j r
def extra (b : Nat) := (b==0).toNat
def wait (b : Nat) := 780+15*extra b
def travel (d b : Nat) := 15*rate d+15*extra b
def lag (b : Nat) := if b=0 then 0 else 5

theorem origin (u : Program) (j : Nat) : hitTime u j 0=0 := rfl

theorem advance (u : Program) (j r : Nat) :
    hitTime u j (r+1)=hitTime u j r+travel (u r) (state u j r) := by
  rw [hitTime,elapsed,earned,credit,hitTime,travel,extra]
  omega

theorem length (b : Nat) :
    extra b≤1 ∧ 780≤wait b ∧ wait b≤795 ∧ lag b≤5 := by
  unfold wait lag extra
  split <;> cases (b==0) <;> decide

theorem positive (d b : Nat) : 800<travel d b := by unfold travel rate;omega

theorem strictStep (u : Program) (j r : Nat) : hitTime u j r<hitTime u j (r+1) := by
  have := positive (u r) (state u j r)
  rw [advance]
  omega

theorem laterHit (u : Program) (j : Nat) (l : k≤r) :
    hitTime u j k≤hitTime u j r := by
  induction r with
  | zero => rw [show k=0 by omega];exact Nat.le_refl _
  | succ r ih =>
    by_cases e : k=r+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (strictStep ..))

def index (u : Program) (j : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => let r := index u j t
           if t+1=hitTime u j (r+1) then r+1 else r

theorem bracket (u : Program) (j t : Nat) :
    hitTime u j (index u j t)≤t ∧ t<hitTime u j (index u j t+1) := by
  induction t with
  | zero =>
    rw [index,origin]
    exact ⟨Nat.le_refl _,strictStep u j 0⟩
  | succ t ih =>
    rw [index]
    split
    · have := strictStep u j (index u j t+1)
      omega
    omega

theorem unique {t : Nat} (l : hitTime u j r≤t) (v : t<hitTime u j (r+1)) :
    index u j t=r := by
  have w := bracket u j t
  by_cases a : index u j t<r
  · have := laterHit u j (show index u j t+1≤r by omega)
    omega
  by_cases b : r<index u j t
  · have := laterHit u j (show r+1≤index u j t by omega)
    omega
  omega

end Silhouette

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
