import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowProbe

/-! All presets act in forward chronological order. The schedule depends only on the preset sequence. No bound on the number of records or the magnitudes appears in the invariant. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def after (u : Program) (r : Nat) : Program := fun k => u (k+r)

def elapsed (u : Program) : Nat → Nat
  | 0 => 0
  | r+1 => elapsed u r+15*rate (u r)

def distance (u : Program) : Nat → Nat
  | 0 => 0
  | r+1 => distance u r+size (u r)

def state (u : Program) (j : Nat) : Nat → Nat
  | 0 => j
  | r+1 => reload (u r) (state u j r)

def earned (u : Program) (j : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => credit (earned u j r) (state u j r)

variable {f : Tape → Tape} {n B i j r : Nat}

theorem times (u : Program) (r : Nat) :
    14850*r≤elapsed u r ∧ 21796*r≤distance u r := by
  induction r with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ r ih =>
    rw [elapsed,distance,rate,size,span]
    omega

theorem walk (p : Supports f n B i j) (u : Program) (r : Nat) :
    ∃g C, Supports g (n+distance u r) C (i+earned u j r) (state u j r) ∧
      steps (ready f n B j u) (elapsed u r)=
        ready g (n+distance u r) C (state u j r) (after u r) := by
  induction r with
  | zero => exact ⟨f,B,p,rfl⟩
  | succ r ih =>
    obtain ⟨g,C,v,h⟩ := ih
    have t := execute v (after u r)
    have b : after u r 0=u r := by simp [after]
    have e : next (after u r)=after u (r+1) := by
      funext k
      unfold next after
      congr 1;omega
    dsimp only at t
    rw [b,e] at t
    rw [distance,←Nat.add_assoc n,elapsed,steps_add,h,t,state,earned,
      show i+credit (earned u j r) (state u j r)=
        credit (i+earned u j r) (state u j r) by unfold credit;omega]
    exact ⟨_,_,Table.cross v (u r),rfl⟩

theorem untilZero (u : Program) (j r z : Nat) (h : z≤state u j r) :
    state u j (r+z)=state u j r-z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [←Nat.add_assoc,state,ih (by omega),reload,if_neg (by omega)]
    omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
