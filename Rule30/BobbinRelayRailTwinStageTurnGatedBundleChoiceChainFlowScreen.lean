import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRun

/-! All counts, signed contacts and zero tests below are samples of ordinary Rule 30 cells on one row. No inverse dynamics or externally written cells are used by the observer. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {f : Tape → Tape} {n B i j r : Nat}

def row (f : Tape → Tape) (n B j : Nat) (u : Program) := Double.config (ready f n B j u) n

def front (y : Row) (u : Program) (r z : Nat) :=
  let t := elapsed u r+15*z
  Rule30.run y t (↑t+408-↑(distance u r))

def probe (y : Row) (u : Program) (r z : Nat) :=
  let t := elapsed u r+780+15*z
  Rule30.run y t (↑t-712-↑(distance u r))

def sign (y : Row) (u : Program) (r z : Nat) :=
  let t := elapsed u r+780+15*z+5
  Rule30.run y t (↑t-711-↑(distance u r))

def observations (y : Row) (u : Program) (r a d : Nat) :=
  (∀z≤a, front y u r z=(z != a)) ∧
  (∀z≤credit a d, probe y u r z=(z != credit a d)) ∧
  sign y u r (credit a d)=(d != 0)

theorem screen (p : Supports f n B i j) (u : Program) (r : Nat) :
    observations (row f n B j u) u r (i+earned u j r) (state u j r) := by
  obtain ⟨g,C,v,h⟩ := walk p u r
  have m := (p (seed 1)).size
  have t := localRead v (after u r)
  dsimp only at t
  rw [←h] at t
  refine ⟨?_,?_,?_⟩
  · intro z l
    have w := t.1 z l
    rw [←steps_add,←run_eq] at w
    dsimp only [atTime,Cascade.frame] at w
    rw [front,row,Double.translate]
    rw [←w];congr 1 <;> omega
  · intro z l
    have w := t.2.1 z l
    rw [←steps_add,←run_eq] at w
    dsimp only [atTime,Cascade.frame] at w
    rw [probe,row,Double.translate]
    rw [←w];congr 1 <;> omega
  have w := t.2.2
  rw [←steps_add,←run_eq] at w
  dsimp only [atTime,Cascade.frame] at w
  rw [sign,row,Double.translate]
  rw [←w];congr 1 <;> omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
