import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallMove

/-! The boundary consists of a solid western half-line. Changing the input only translates it and changes the phase of its periodic motion. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Flow.Paths Tag.Return.Needle
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G : Nat}

def phase (G i t : Nat) : Int := ↑t-15*↑(factor G*i : Nat)
def lastOn (M : Machine) (G i t : Nat) := ↑t+407-path M G (phase G i t)
def sample (M : Machine) (G i : Nat) (p : Point) :=
  decide (path M G (phase G i p.1) < ↑p.2)

theorem halfLine (M : Machine) (G i : Nat) (p : Point) :
    sample M G i p=true ↔ (↑p.1+408-↑p.2 : Int)≤lastOn M G i p.1 := by
  rw [sample,decide_eq_true_eq,lastOn]
  omega

theorem unitStep (h : Fits M G) (i t : Nat) :
    lastOn M G i (t+1)=lastOn M G i t ∨
    lastOn M G i (t+1)=lastOn M G i t-1 := by
  have := motion h (phase G i t)
  rw [lastOn,lastOn,show phase G i (t+1)=phase G i t+1 by unfold phase;omega]
  omega

def period (M : Machine) (G : Nat) := 30855*G*(2*M.d)
def drift (M : Machine) (G : Nat) := 14424*G*(2*M.d)

theorem periods (h : Fits M G) : 0<period M G ∧ 0<drift M G := by
  have g := positive h
  have l := M.pos
  exact ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega)⟩

theorem translate (h : Fits M G) (i t : Nat) :
    lastOn M G i (t+period M G)=lastOn M G i t-↑(drift M G) := by
  have u : (↑(period M G):Int)=duration G*(slots M*1) := by
    simp [period,duration,slots]
  have w : slots M*1*widthRay G=↑(period M G)+↑(drift M G) := by
    rw [Int.mul_one,Int.mul_comm,widthRay,slots,period,drift]
    simp [Int.mul_assoc]
    omega
  have e : phase G i (t+period M G)=phase G i t+duration G*(slots M*1) := by
    unfold phase
    omega
  rw [lastOn,lastOn,e,shift h,w]
  omega

theorem periodic (h : Fits M G) (i t : Nat) :
    lastOn M G i (t+period M G+1)-lastOn M G i (t+period M G)=
      lastOn M G i (t+1)-lastOn M G i t := by
  rw [show t+period M G+1=t+1+period M G by omega,translate h,translate h]
  omega

theorem inputShift (M : Machine) (G i k t : Nat) :
    lastOn M G (i+k) (t+15*(factor G*k))=lastOn M G i t+15*↑(factor G*k : Nat) := by
  have e : phase G (i+k) (t+15*(factor G*k))=phase G i t := by
    rw [phase,phase,Nat.mul_add]
    omega
  rw [lastOn,lastOn,e]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
